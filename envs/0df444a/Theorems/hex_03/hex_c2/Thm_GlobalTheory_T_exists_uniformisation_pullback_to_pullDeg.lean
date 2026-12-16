-- Prove2me | Theorems.hex_03.hex_c2.Thm_GlobalTheory_T_exists_uniformisation_pullback_to_pullDeg
-- name    : GlobalTheory.T.exists_uniformisation_pullback_to_pullDeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:44:06.736787+00:00
-- url     : https://prove2.me/theorems/03c26b0b-359f-5a13-b96d-5ff0ccfdb709
-- title:
--   T: exists uniformisation pullback to pull Deg
-- statement:
--   The T construction uses the exists uniformisation pullback to pull Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisationPullbackToPullDegStatement.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisationPullbackToPullDegStatement.lean#L11-L18

import Mathlib
import Definitions.hex_c9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationPullbackToPullDeg
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDeterminedByDegenerationDataNormalStatement
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationPullbackToPullDegStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_3f.hex_36.Thm_GlobalTheory_Mum_SamePol_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_uniformisation_pullback_to_pullDeg : ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (I : Ideal R) (I' : Ideal R'),
    AdmBase R I → AdmBase R' I' → ∀ (φ : R →+* R'), Function.Injective φ → I.map φ ≤ I' →
    ∀ (D : DegData R I) (D' : DegData R' I') (hD : IsPullDeg φ D.toPre D'.toPre)
      (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G],
      IsSemiAbelian G → ∀ (U : Unif I D A G),
      ∃ (A' : PolAV (Spec (CommRingCat.of (FractionRing R')))) (U' : Unif I' D' A' ((Over.pullback (specOf φ)).obj G)),
        IsPullUnif φ hD (Iso.refl _) U U' := by sorry
