-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Psplit.locAll_of_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:17:26.184593+00:00
-- url     : https://prove2.me/submissions/d730c722-31d5-417d-958e-13d3d1118c08

import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
import Definitions.hex_15.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ContinuousCp
import Definitions.hex_18.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_Psplit
import Theorems.hex_a6.hex_2e.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_fib_split
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a3.hex_c6.Thm_GroundTheory_Automorphic_Whittaker_supportedIn_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Loc.Psplit
theorem _root_.solution : PositivityTheory.RgUd.TP.Loc.Split k → PositivityTheory.RgUd.TP.Loc.LocChi k → LocAll k := by
  intro hSp hLC n Z _hZ hP ξ hS hI
  have hU : IsOpen {p : Sp k n | p.2 ≠ 0} := (isClosed_eq continuous_snd continuous_const).isOpen_compl
  refine hLC n Z _ hU (fun χ ξ' hS' hI' f hf => ?_) ξ hS hI
  obtain ⟨m, F, hF, hi⟩ := hP χ
  obtain ⟨η, hη, hsum⟩ := fib_split hSp Z χ F hF ξ' hS' hI'
  rw [hsum f (supportedIn_mono (subset_univ _) hf)]
  exact Finset.sum_eq_zero fun i _ => hi i (η i) (hη i).1 (hη i).2 f hf
end PositivityTheory.RgUd.TP.Loc.Psplit
