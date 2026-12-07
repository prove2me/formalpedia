-- Prove2me | Theorems.hex_0f.hex_e5.Thm_GlobalTheory_ProjVar_Var_finiteType_restrict_affineOpen
-- name    : GlobalTheory.ProjVar.Var.finiteType_restrict_affineOpen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:39:08.501783+00:00
-- url     : https://prove2.me/theorems/0fe5587c-c5d1-5837-9b96-b8b4287d761f
-- title:
--   Var: finite Type restrict affine Open
-- statement:
--   The Var construction uses the finite Type restrict affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeRestrictAffineOpen.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeRestrictAffineOpen.lean#L9-L20

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_c2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeRestrictAffineOpen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.ProjVar.Var

theorem GlobalTheory.ProjVar.Var.finiteType_restrict_affineOpen : ∀ (F : Type) [Field F] (Y : Var F) (V : Y.X.Opens), IsAffineOpen V →
    ((Y.X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp (algebraMap F Γ(Y.X, ⊤))).FiniteType := by sorry
