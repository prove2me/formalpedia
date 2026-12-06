-- Prove2me | solution 1 for GlobalTheory.LvT.Built.UK.Corr.eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:40.882066+00:00
-- url     : https://prove2.me/submissions/baa9d1ab-f23f-4a15-b8e8-85e4262d3cef

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
import Theorems.hex_b2.hex_de.Thm_GlobalTheory_LvT_Built_UK_vec_surj
import Theorems.hex_ca.hex_22.Thm_GlobalTheory_LvT_Pts_pp_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.UK
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂)
variable {q : ℕ} {F : Type} [Field F] {Lc Lc' : LocF q F} {n : ℕ} (e : Lc'.K ≃+* Lc.K)
variable {e}
namespace GlobalTheory.LvT.Built.UK
namespace Corr
theorem _root_.solution {p p' : LocF.PP Lc n} {r r' : LocF.PP Lc' n} (h : Corr e p r) (h' : Corr e p' r') : p = p' ↔ r = r' := by
  constructor
  · rintro rfl
    exact pp_ext (fun x => (h x).1.symm.trans (h' x).1) fun x _ => (h x).2.symm.trans (h' x).2
  · rintro rfl
    refine pp_ext (fun y => ?_) fun y _ => ?_
    · obtain ⟨x, rfl⟩ := vec_surj e y
      exact (h x).1.trans (h' x).1.symm
    · obtain ⟨x, rfl⟩ := vec_surj e y
      exact (h x).2.trans (h' x).2.symm
end Corr
end GlobalTheory.LvT.Built.UK
