-- Prove2me | Theorems.hex_31.hex_66.Thm_PositivityTheory_Xgn_FramedPointSpecialization_frame_up_down
-- name    : PositivityTheory.Xgn.FramedPointSpecialization.frame_up_down
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:17:55.937164+00:00
-- url     : https://prove2.me/theorems/31669c8c-2505-5dba-b2c0-4f59c7b85471
-- title:
--   Framed Point Specialization: frame up down
-- statement:
--   The Framed Point Specialization construction uses the frame up down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FramedPointSpecialization.lean#L101-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FramedPointSpecialization.lean#L101-L143

import Mathlib
import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_36.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtension
import Definitions.hex_29.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameIffEigenspaceBasis
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChange
import Definitions.hex_bb.hex_f0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FramedPointSpecialization
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FramedPointSpecialization

theorem PositivityTheory.Xgn.FramedPointSpecialization.frame_up_down {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] [Smooth G.hom] {F F' : Type} [Field F]
    [Field F'] (f : F →+* F') (x : Sp F ⟶ S) (x' : Sp F' ⟶ S) (hx : x' = spMap f ≫ x) {P : Type} [CommRing P]
    (act : OAct P G) (σ : P →+* F) (n : ℕ) :
    (∀ v : Fin n → (epsAt x ⟶ G), IsEigFrame act x σ v → ∃ v' : Fin n → (epsAt x' ⟶ G),
      IsEigFrame act x' (f.comp σ) v' ∧ ∀ i, (v' i).left = spMap (dualMap f) ≫ (v i).left) ∧
    ∀ v' : Fin n → (epsAt x' ⟶ G), IsEigFrame act x' (f.comp σ) v' →
      ∃ v : Fin n → (epsAt x ⟶ G), IsEigFrame act x σ v := by sorry
