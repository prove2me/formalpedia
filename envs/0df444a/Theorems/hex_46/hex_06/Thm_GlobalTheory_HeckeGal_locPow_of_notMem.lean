-- Prove2me | Theorems.hex_46.hex_06.Thm_GlobalTheory_HeckeGal_locPow_of_notMem
-- name    : GlobalTheory.HeckeGal.locPow_of_notMem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:14:28.281647+00:00
-- url     : https://prove2.me/theorems/46066f68-6547-4f37-ae9b-d1499bd2cc52
-- title:
--   Hecke Gal: loc Pow of not Mem
-- statement:
--   The Hecke Gal construction uses the loc Pow of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ExistsUniqueHcharOfFiniteOrder.lean#L148-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ExistsUniqueHcharOfFiniteOrder.lean#L148-L151

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeGal
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.HeckeGal.locPow_of_notMem (ι : Qbar l ≃+* ℂ) (n : (E →+* ℂ) → ℤ) {v : HeightOneSpectrum (𝓞 E)}
    (hv : ((l : ℕ) : 𝓞 E) ∉ v.asIdeal) (y : v.adicCompletion E) : locPow ι n v y = 1 := by sorry
