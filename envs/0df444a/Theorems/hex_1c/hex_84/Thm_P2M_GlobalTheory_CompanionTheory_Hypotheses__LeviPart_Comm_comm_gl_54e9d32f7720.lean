-- Prove2me | Theorems.hex_1c.hex_84.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_comm_gl_54e9d32f7720
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_comm_gl_54e9d32f7720
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:51.063957+00:00
-- url     : https://prove2.me/theorems/1c84dc1a-53f3-5b10-9c84-8c5eeaa29fd8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm comm gl 54e9d32f7720: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm comm gl 54e9d32f7720
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm comm gl 54e9d32f7720 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm comm gl 54e9d32f7720 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L208-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L208-L250

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_comm_gl_54e9d32f7720 (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {T : Finset (Fin r)} {k : Fin r}
    {x y : GAd σ J} (hx : x ∈ glPart σ J X Y T k)
    (hy : (GlobalTheory.AdelicU.matHom (AF F) σ J y).1 * (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) =
      (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F))) : Commute x y := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«comm_gl» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_comm_gl_54e9d32f7720
