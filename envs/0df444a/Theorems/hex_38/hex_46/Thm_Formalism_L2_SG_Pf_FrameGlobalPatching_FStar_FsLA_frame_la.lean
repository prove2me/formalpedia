-- Prove2me | Theorems.hex_38.hex_46.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_frame_la
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.frame_la
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:48:46.71498+00:00
-- url     : https://prove2.me/theorems/3846d19e-eab2-5718-a7ff-40b8080e7085
-- title:
--   Fs LA: frame la
-- statement:
--   The Fs LA construction uses the frame la property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L151-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L151-L311

import Mathlib
import Definitions.hex_90.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarSteps
import Definitions.hex_a9.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrameLA
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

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
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.frame_la {r : ℕ} {T T' : E} (F : FlagG S r T) (f₁ : Fin (r + 1) → S.V)
    (h1 : ∀ a b, (a ≠ Fin.last r ∨ b ≠ Fin.last r) → S.hT (f₁ a) (f₁ b) = 0)
    (h2 : S.hT (f₁ (Fin.last r)) (f₁ (Fin.last r)) = -T')
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (hZ : Z.det ≠ 0) (hZ₁ : (gram S f₁ F.fvec).det ≠ 0)
    (hx : leadMinorE (gram S f₁ F.fvec) r * Z.det = leadMinorE Z r * (gram S f₁ F.fvec).det) :
    ∃ F₂ : FlagG S r T', Zhat F F₂ = Z ∧
      Z.det • om S F.fvec f₁ - (gram S f₁ F.fvec).det • om S F.fvec F₂.fvec ∈ F.X ∧
      ∀ b, F₂.fvec b ∈ Submodule.span E (Set.range (Sum.elim F.fvec f₁)) := by sorry
