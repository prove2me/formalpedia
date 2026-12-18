-- Prove2me | Theorems.hex_42.hex_26.Thm_GlobalTheory_GrFilt_span_blockTriangular
-- name    : GlobalTheory.GrFilt.span_blockTriangular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:26:03.118118+00:00
-- url     : https://prove2.me/theorems/42262178-8d59-5760-828b-6a49744f3ed9
-- title:
--   Gr Filt: span block Triangular
-- statement:
--   The Gr Filt construction uses the span block Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFramesFiltrationGeneric.lean#L16-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFramesFiltrationGeneric.lean#L16-L58

import Mathlib
import Definitions.hex_2c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameCokernelP
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagOfTriangularFrames
import Definitions.hex_b3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFramesFiltrationGeneric
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.VB GlobalTheory.LieFilt GlobalTheory.GrFilt
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM germ_resM)
open scoped Classical
open GlobalTheory GlobalTheory.GrFilt

theorem GlobalTheory.GrFilt.span_blockTriangular {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {ι : Type} [Fintype ι]
    {r : ι → ℕ} {W' : ι → Type*} [∀ a, AddCommGroup (W' a)] [∀ a, Module K (W' a)] (o : ι → ℕ)
    (ho : Function.Injective o) (C : (Σ a, Fin (r a)) → W) (B : ∀ a, Module.Basis (Fin (r a)) K (W' a))
    (t : (Σ a, Fin (r a)) → W) (w : ∀ a, Fin (r a) → W' a) (m : (Σ a, Fin (r a)) → (Σ a, Fin (r a)) → K)
    (ht : ∀ y, t y = ∑ z, m y z • C z) (h0 : ∀ y z, o y.1 < o z.1 → m y z = 0)
    (h1 : ∀ a i j, m ⟨a, i⟩ ⟨a, j⟩ = (B a).repr (w a i) j) (hw : ∀ a, Submodule.span K (Set.range (w a)) = ⊤)
    (k : ℕ) : Submodule.span K (t '' {z | o z.1 < k}) = Submodule.span K (C '' {z | o z.1 < k}) := by sorry
