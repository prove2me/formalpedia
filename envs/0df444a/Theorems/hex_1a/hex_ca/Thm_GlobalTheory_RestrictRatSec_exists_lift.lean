-- Prove2me | Theorems.hex_1a.hex_ca.Thm_GlobalTheory_RestrictRatSec_exists_lift
-- name    : GlobalTheory.RestrictRatSec.exists_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:42:52.835794+00:00
-- url     : https://prove2.me/theorems/1aca8fb0-11eb-5e77-bbeb-849743ce61d3
-- title:
--   Restrict Rat Sec: exists lift
-- statement:
--   The Restrict Rat Sec construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalSectionExtension.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalSectionExtension.lean#L45-L58

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_69.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSectionExtension
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
set_option autoImplicit false
open GlobalTheory GlobalTheory.RestrictRatSec

theorem GlobalTheory.RestrictRatSec.exists_lift {X Y : Scheme.{0}} [IsIntegral Y] (j : Y ⟶ X) [SurjectiveOnStalks j] (x : Y)
    {f : Y.functionField} (hf : UnitAt x f) :
    ∃ (W : X.Opens) (hx : j x ∈ W) (a : Γ(X, W)), j x ∈ X.basicOpen a ∧
      fnOf (j ⁻¹ᵁ W) (gen_mem (x := x) hx) ((j.appLE W _ le_rfl).hom a) = f := by sorry
