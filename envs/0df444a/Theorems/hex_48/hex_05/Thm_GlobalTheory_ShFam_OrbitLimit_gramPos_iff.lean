-- Prove2me | Theorems.hex_48.hex_05.Thm_GlobalTheory_ShFam_OrbitLimit_gramPos_iff
-- name    : GlobalTheory.ShFam.OrbitLimit.gramPos_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:42:28.405998+00:00
-- url     : https://prove2.me/theorems/4805f4f1-b9c2-5033-bca2-6703070ecc60
-- title:
--   Orbit Limit: gram Pos iff
-- statement:
--   The Orbit Limit construction uses the gram Pos iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L226-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L226-L240

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_96.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DetSubUpper
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivialMonodromyOrbitConvergesSymmetricDomain
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.BdArc Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.OrbitLimit

theorem GlobalTheory.ShFam.OrbitLimit.gramPos_iff {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {N : ℕ} (X : Data E N)
    {x : Frame X.Ψ N} {τ : X.Ψ} {P y : Matrix (Fin N) (Fin N) ℂ} (hP : gram τ.1 X.Gm P = Jm N X.p0)
    (hx : mat x τ = P * y) :
    (X.gramPos x τ).PosDef ↔ ((y.submatrix id (Fin.castLE X.p0_le))ᴴ * Jm N X.p0 *
      y.submatrix id (Fin.castLE X.p0_le)).PosDef := by sorry
