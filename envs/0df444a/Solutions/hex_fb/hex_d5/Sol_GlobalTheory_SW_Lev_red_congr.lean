-- Prove2me | solution 1 for GlobalTheory.SW.Lev.red_congr
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:09:47.39353+00:00
-- url     : https://prove2.me/submissions/618153a3-58c5-4f7f-93b2-dd4aad3643fd

import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory.SW GlobalTheory.SW.Lev Matrix
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (D : Level X)
variable {D}
theorem _root_.solution {u u' : Fin r → Fin r → E} {k : GL (Fin r) (𝓞 E ⧸ D.𝔪)}
    (H : ∀ i, Cong X D.𝔪 (u' i) (u i)) (h : D.Red u k) : D.Red u' k  := by
  obtain ⟨k', hk, hc⟩ := h
  refine ⟨k', hk, fun i => ?_⟩
  have trans : ∀ a b c : Fin r → E, Cong X D.𝔪 a b → Cong X D.𝔪 b c → Cong X D.𝔪 a c := by
    rintro a b c ⟨s, hs, ms⟩ ⟨t, ht, mt⟩
    refine ⟨s * t, ?_, ?_⟩
    · rw [← Ideal.span_singleton_mul_span_singleton]
      exact hs.mul_left ht
    · have e : (s * t) • (a - c) = t • (s • (a - b)) + s • (t • (b - c)) := by
        rw [smul_smul, smul_smul, mul_comm t s, ← smul_add, sub_add_sub_cancel]
      rw [e]
      exact add_mem (Submodule.smul_mem _ t ms) (Submodule.smul_mem _ s mt)
  exact trans _ _ _ (H i) (hc i)

