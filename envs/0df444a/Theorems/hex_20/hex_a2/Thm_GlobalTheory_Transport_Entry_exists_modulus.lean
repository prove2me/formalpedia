-- Prove2me | Theorems.hex_20.hex_a2.Thm_GlobalTheory_Transport_Entry_exists_modulus
-- name    : GlobalTheory.Transport.Entry.exists_modulus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:52:59.236184+00:00
-- url     : https://prove2.me/theorems/20a2db51-865c-557a-b7fd-77c337af8e70
-- title:
--   Entry: exists modulus
-- statement:
--   The Entry construction uses the exists modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsInvOfNear.lean#L247-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsInvOfNear.lean#L247-L327

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_29.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartReadsAtClassGL
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruentOneMemStepLevelLevelCharEqOne
import Definitions.hex_d8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCharDetEqOneOfCongrOneModPow
import Definitions.hex_27.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInvOfNear
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.Entry
open NumberField IsDedekindDomain Matrix
open Formalism.L2.Col Formalism.L2.DIV Formalism.BasicNotions Formalism.UG GlobalTheory.Mem.Col2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {hc : CMData F E} {a b : ℕ}
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Transport.Entry.exists_modulus {k y : GL (Fin a) (AfE F E)} {k' y' : GL (Fin b) (AfE F E)} {p q : DecoF E a ST SG Q} {p' q' : DecoF E b ST SG Q}
    (hp : IsPtOf hc k p) (hp' : IsPtOf hc k' p') (hq : IsPtOf hc (y * k) q) (hq' : IsPtOf hc (y' * k') q') (w : SG) {d : E} (hd : d ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ M₀ : ℕ, M ∣ M₀ → ∀ x x₀ : HomE E a b,
      (∀ r s, Valued.v (adAt F w.1 (((y'⁻¹ : GL (Fin b) (AfE F E)).1 *
        ((LinearMap.toMatrix' x).map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) : Matrix (Fin b) (Fin a) (AfE F E)) * y.1 -
          ((LinearMap.toMatrix' x₀).map (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) : Matrix (Fin b) (Fin a) (AfE F E))) r s)) ≤
        Valued.v ((M₀ : ℕ) : w.1.adicCompletion E)) →
      ∃ (U : Matrix (Fin a) (Fin a) (w.1.adicCompletion E)) (U' : Matrix (Fin b) (Fin b) (w.1.adicCompletion E)),
        MLe Valued.v (U - 1) (WithZero.exp (-((1 : ℕ) : ℤ))) ∧ MLe Valued.v (U' - 1) (WithZero.exp (-((1 : ℕ) : ℤ))) ∧
        MLe Valued.v (U' * (LinearMap.toMatrix' (inFr (q.deco.1.liftFr w) (q'.deco.1.liftFr w) x)).map (algebraMap E (w.1.adicCompletion E)) -
          (LinearMap.toMatrix' (inFr (p.deco.1.liftFr w) (p'.deco.1.liftFr w) x₀)).map (algebraMap E (w.1.adicCompletion E)) * U)
          (w.1.valuation E d) := by sorry
