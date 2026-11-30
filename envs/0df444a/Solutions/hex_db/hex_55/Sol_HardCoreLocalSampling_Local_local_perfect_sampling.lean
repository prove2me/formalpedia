-- Prove2me | solution 1 for HardCoreLocalSampling.Local.local_perfect_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:26:08.526923+00:00
-- url     : https://prove2.me/submissions/7b6cc72c-a001-462e-b401-3a6bd411595f

import Definitions.hex_3a.hex_19.Def_HCLS_C1a
import Definitions.hex_31.hex_17.Def_HCLS_C1b
import Definitions.hex_0d.hex_1f.Def_HCLS_C2
import Definitions.hex_a4.hex_dd.Def_HCLS_C3
import Definitions.hex_45.hex_ed.Def_HCLS_C4
import Definitions.hex_f8.hex_1e.Def_HCLS_C5
import Definitions.hex_bf.hex_65.Def_HCLS_C6
import Definitions.hex_57.hex_96.Def_HCLS_D4

open HardCoreLocalSampling.Local HCLS

theorem solution :
    ∃ code : ℕ × ℕ × ℕ → List InstrCode, Computable code ∧
      ∀ (Delta : ℕ) (lam : ℚ), Standing Delta lam →
        let P := decodeProgram (code (Delta, lam.num.toNat, lam.den))
        ∃ Cw : NNReal, ∀ κ : ℕ, ∃ (Cb : NNReal) (e : ℕ),
          ∀ (I : LocalInstance), ValidInput I Delta → I.LabelsBounded κ → ∀ v : I.vertices,
            ExactUnoccupiedBit P I lam v ∧
            Measurable (fun ω => wordWork P I.oracle ω noExt (queryConfig v)) ∧
            Measurable (fun ω => bitWork P I.oracle ω noExt (queryConfig v)) ∧
            ∫⁻ ω, wordWork P I.oracle ω noExt (queryConfig v) ∂fairMeasure ≤ Cw ∧
            ∫⁻ ω, bitWork P I.oracle ω noExt (queryConfig v) ∂fairMeasure ≤
              polylogBound Cb e I.n := by
  have hr := residCode_spec membCode membCode_spec
  have hn := nodeCode_spec (residCode membCode) (unfCode (residCode membCode)) sqrtCode hr
    (unfCode_spec _ hr) sqrtCode_spec
  have hf := facCode_spec _ bernCode hn bernCode_spec
  exact main_of_specs initCode _ initCode_spec (rootCode_spec _ _ _ hn bernCode_spec hf)
