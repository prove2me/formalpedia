-- Prove2me | Theorems.hex_16.hex_c4.Thm_GlobalTheory_FlatModel_EigLift_char_eq
-- name    : GlobalTheory.FlatModel.EigLift.char_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:25:09.007422+00:00
-- url     : https://prove2.me/theorems/16c444f7-4265-5e44-8f17-1e30bdc79bae
-- title:
--   Eig Lift: char eq
-- statement:
--   The Eig Lift construction uses the char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelEmbeddingFirst.lean#L74-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelEmbeddingFirst.lean#L74-L98

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparison
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelEmbeddingFirst
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_3f.hex_21.Thm_GlobalTheory_PullLinear_char_eq
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.EigLift

theorem GlobalTheory.FlatModel.EigLift.char_eq {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l' : Level H}
    {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'} {W : ValuationSubring ℂ}
    (Y : Model Xo' c' (c'.V W).subtype) (r : Xo'.XF c' ⟶ Xo.XF c) (hle : c.F ≤ c'.F) (hI : OverIncl r hle)
    (σ : E →+* ℂ) {A : Type} [CommRing A] (ξ : Sp A ⟶ Y.X) (β : c'.V W →+* A) (hβ : ξ ≫ Y.s = spMap β)
    {K : Type} [CommRing K] (φ : A →+* K) (io : c.F →+* K) (yy : Sp K ⟶ Xo'.XF c')
    (hyy : yy ≫ Y.j = spMap φ ≫ ξ) (hio : yy ≫ r ≫ pullback.snd _ _ = spMap io) (a : 𝓞 E) :
    φ (β (embV c' W σ a)) = io (embK c σ a) := by sorry
