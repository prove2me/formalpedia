-- Prove2me | Theorems.hex_04.hex_f1.Thm_GlobalTheory_T_inertia_pow_residueCard_sub_one_apply_of_pow_mem
-- name    : GlobalTheory.T.inertia_pow_residueCard_sub_one_apply_of_pow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:35:46.202222+00:00
-- url     : https://prove2.me/theorems/04f14caf-14c7-5059-b880-34fe786f5701
-- title:
--   T: inertia pow residue Card sub one apply of pow mem
-- statement:
--   The T construction uses the inertia pow residue Card sub one apply of pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertiaPowResidueCardSubOneApplyOfPowMemStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertiaPowResidueCardSubOneApplyOfPowMemStatement.lean#L7-L10

import Mathlib
import Definitions.hex_43.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaPowResidueCardSubOneApplyOfPowMem
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_9e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaPowResidueCardSubOneApplyOfPowMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inertia_pow_residueCard_sub_one_apply_of_pow_mem : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] (v : HeightOneSpectrum (𝓞 E))
    (A : ValuationSubring Ω), IsPlaceOver A v → ∀ (w : E) (π : Ω), π ^ (normV v - 1) = algebraMap E Ω w →
    ∀ ρ ∈ Ine (F := E) A, (ρ ^ (normV v - 1)) π = π := by sorry
