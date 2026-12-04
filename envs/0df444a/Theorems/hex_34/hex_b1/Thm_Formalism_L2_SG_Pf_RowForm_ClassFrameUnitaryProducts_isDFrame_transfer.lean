-- Prove2me | Theorems.hex_34.hex_b1.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameUnitaryProducts_isDFrame_transfer
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts.isDFrame_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:53:07.87863+00:00
-- url     : https://prove2.me/theorems/34b1053b-d57f-524c-9131-aaf2e5661fef
-- title:
--   Class Frame Unitary Products: is DFrame transfer
-- statement:
--   The Class Frame Unitary Products construction uses the is DFrame transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameOO1FrameValPiIso.lean#L59-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrameOO1FrameValPiIso.lean#L59-L82

import Mathlib
import Definitions.hex_34.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClassFrameCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_8d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrameOO1FrameValPiIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting MeasureTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts
variable {D : D7} (X : HidaSetting D)
variable {n r k : ℕ}

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameUnitaryProducts.isDFrame_transfer (ε : Fin n → Bool) (f f' : Fin (r + 1) → Fin n → ℂ) (g₁ gi₁ g₂ gi₂ : Matrix (Fin n) (Fin n) ℂ)
    (wb wb' : Fin k → Fin n → ℂ) (i0 i0' : Fin k) (h h' : Matrix (Fin k) (Fin k) ℂ)
    (hN1 : nrm1 ε f f' g₁ wb = nrm1 ε f f' g₂ wb) (hN2 : nrm2 ε f f' g₁ gi₁ wb' = nrm2 ε f f' g₂ gi₂ wb')
    (hU : ∀ y₂ : Fin n → ℂ, (∀ a, Formalism.L2.SG.HidaSetting.hJ ε (f a) y₂ = 0) →
      (∀ b, Formalism.L2.SG.HidaSetting.hJ ε (g₂ *ᵥ f' b) y₂ = 0) →
        ∃ y₁ : Fin n → ℂ, (∀ a, Formalism.L2.SG.HidaSetting.hJ ε (f a) y₁ = 0) ∧
          (∀ b, Formalism.L2.SG.HidaSetting.hJ ε (g₁ *ᵥ f' b) y₁ = 0) ∧
          Formalism.L2.SG.RealObj.wCoord ε wb y₁ = Formalism.L2.SG.RealObj.wCoord ε wb y₂ ∧
          Formalism.L2.SG.RealObj.wCoord ε wb' (gi₁ *ᵥ y₁) = Formalism.L2.SG.RealObj.wCoord ε wb' (gi₂ *ᵥ y₂))
    (hD : Formalism.L2.SG.RealObj.IsDFrame ε f f' g₁ gi₁ wb wb' i0 i0' h h') :
    Formalism.L2.SG.RealObj.IsDFrame ε f f' g₂ gi₂ wb wb' i0 i0' h h' := by sorry
