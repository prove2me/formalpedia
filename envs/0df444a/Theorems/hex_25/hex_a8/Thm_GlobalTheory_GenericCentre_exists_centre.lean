-- Prove2me | Theorems.hex_25.hex_a8.Thm_GlobalTheory_GenericCentre_exists_centre
-- name    : GlobalTheory.GenericCentre.exists_centre
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:51:01.06054+00:00
-- url     : https://prove2.me/theorems/25a8ca5f-ddd6-5273-84c9-333370e87452
-- title:
--   Generic Centre: exists centre
-- statement:
--   The Generic Centre construction uses the exists centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueFactor.lean#L77-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueFactor.lean#L77-L134

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_c4.hex_2a.Def_Formalism_LocalToGlobal_ProjectiveLattices_KapTrdegPf
import Definitions.hex_f6.hex_ae.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtPtUnique
import Definitions.hex_0b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrPointLiftingStatement
import Definitions.hex_64.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteDvrResidueTranscendenceStatement
import Definitions.hex_da.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorsEigenBasis
import Definitions.hex_6c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFrameExtensionExists
import Definitions.hex_36.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationBoundOverDvrStatement
import Definitions.hex_a4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueFactor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FactorDepth
open GlobalTheory GlobalTheory.GenericCentre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
variable {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.GenericCentre.exists_centre (la : HeightOneSpectrum (𝓞 c.F)) (Y : Model Xo c β) (hB : PointsOfFlagModel.BaseAt la β) (Z : Comp Xo c) :
    ∃ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (_ : OverLa la T.V io e) (yt : Sp T.V ⟶ Y.X) (z : Sp T.Fr ⟶ Xo.XF c)
      (ξ : Y.X) (ι : Y.X.residueField ξ →+* ResidueField T.V),
      z ≫ Y.j = spMap (algebraMap T.V T.Fr) ≫ yt ∧ z ≫ pullback.snd _ _ = spMap io ∧
      (∀ q, z q ∈ (Z : Set (Xo.XF c))) ∧ spMap ι ≫ Y.X.fromSpecResidueField ξ = spMap (residue T.V) ≫ yt ∧
      TrdegGe (Y.X.residueField ξ) Dw.dim ∧
      ∃ s : ℕ → ResidueField T.V, letI := ι.toAlgebra; AlgebraicIndependent (Y.X.residueField ξ) s := by sorry
