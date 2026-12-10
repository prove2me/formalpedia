-- Prove2me | solution 1 for GlobalTheory.Core.Rk.RowRead.rowEmb_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T13:49:13.972736+00:00
-- url     : https://prove2.me/submissions/d43e9fd4-76a0-4c02-a048-132d1639c423

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTrueColsRowInt
import Definitions.hex_79.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DisjointReferenceTwistPrimes
import Theorems.hex_90.hex_02.Thm_GlobalTheory_Core_Rk_RowRead_map_mem_span_range
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_3c.hex_c0.Thm_GlobalTheory_PerQ_RowIntModel_eq_top_of_rowEmb_mem
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Core.Rk
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.RowRead
open GlobalTheory.PeriodOnStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs) {I : ChainIn X.E X.K X.Tau R} (b0 : (I.S R.m).β)
  (til : ∀ b, (stepX Ch sel mu P).D b → (I.S R.m).D b0) (ext : ∀ b, (stepX Ch sel mu P).G b →* (I.S R.m).G b0)
  (tz : X.E) (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K))) (σ : X.K →+* ℂ)
namespace GlobalTheory.Core.Rk.RowRead
theorem _root_.solution (hX : X.Ok) {J : Type} {φ : J → MtildeV W Ch sel mu P} (h : Submodule.span X.K (Set.range φ) = ⊤) :
    Submodule.span ℂ (Set.range fun a => rowEmb W Ch sel mu P b0 til ext tz (fun _ => ⊤) hd σ (φ a)) = ⊤ :=
  GlobalTheory.PerQ.RowIntModel.eq_top_of_rowEmb_mem W Ch sel mu P b0 til ext tz hd σ hX _ fun z _ =>
    map_mem_span_range (rowEmb W Ch sel mu P b0 til ext tz (fun _ => ⊤) hd σ) h z
end GlobalTheory.Core.Rk.RowRead
