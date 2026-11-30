-- Prove2me | Theorems.hex_2c.hex_ce.Thm_PositivityTheory_RgUd_TP_Loc_Uni_det_conjB
-- name    : PositivityTheory.RgUd.TP.Loc.Uni.det_conjB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:31:18.48049+00:00
-- url     : https://prove2.me/theorems/2ccee1e4-ccb8-5447-a1b2-1728b4879f7e
-- title:
--   Uni: det conj B
-- statement:
--   The Uni construction uses the det conj B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/SymmetricIndices/DetMulLeftEq.lean#L57-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/LocalTraceForms/SymmetricIndices/DetMulLeftEq.lean#L57-L80

import Definitions.hex_4d.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceForm
import Definitions.hex_f5.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_IsClosedGzS
import Definitions.hex_fe.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_SymmetricIndices_DetMulLeftEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Uni
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF
variable {k : Type} [Field k] {n : ℕ}

theorem PositivityTheory.RgUd.TP.Loc.Uni.det_conjB (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (τ : Matrix (Fin n) (Fin n) k →ₗ[k] k)
    (hsym : ∀ x ∈ Bz Z, ∀ y ∈ Bz Z, τ (x * y) = τ (y * x))
    (hnd : ∀ x ∈ Bz Z, (∀ y ∈ Bz Z, τ (x * y) = 0) → x = 0)
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (h : GL (Fin n) k) (hh : h ∈ Gz Z) : LinearMap.det (conjB Z h hh) = 1 := by sorry
