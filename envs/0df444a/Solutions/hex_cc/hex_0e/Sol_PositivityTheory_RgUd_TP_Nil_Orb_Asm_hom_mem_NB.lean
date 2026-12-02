-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Orb.Asm.hom_mem_NB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:29:14.818666+00:00
-- url     : https://prove2.me/submissions/99828ba3-4ae6-454e-a1bd-5dad2713a3e3

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
import Definitions.hex_dc.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_OrbitRepresentatives_Reps0
import Definitions.hex_68.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusHeights_StepModH
import Definitions.hex_5d.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusSquares_ModBoundT
import Definitions.hex_e1.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_HomomorphismContinuity_T2SpaceLocalField
import Theorems.hex_07.hex_c4.Thm_GroundTheory_Automorphic_Whittaker_GoodPiece_smul
import Theorems.hex_b7.hex_fe.Thm_PositivityTheory_RgUd_T_Desc_Asm_isClosed_Bz
import Theorems.hex_6e.hex_08.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_action_mem_orbit_closure
import Theorems.hex_af.hex_07.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_comp_mem_supportedIn
import Theorems.hex_62.hex_7a.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_exists_open_orbit
import Theorems.hex_8c.hex_ff.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_isClosed_Bz
import Theorems.hex_09.hex_ee.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_isNilpotent_iff_pow
import Theorems.hex_25.hex_34.Thm_PositivityTheory_RgUd_T_Nil_Orb_Oasm_orb_subset_UU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil Set Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb PositivityTheory.RgUd.TP.Nil.Orb.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
open PositivityTheory.RgUd.T.Nil.Orb (GzS orb stab modul act_mul act_one)
open PositivityTheory.RgUd.T.Nil.Orb.Oasm (exists_open_orbit isClosed_Bz isNilpotent_iff_pow comp_mem_supportedIn orb_subset_UU
  action_mem_orbit_closure)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
attribute [local instance] PositivityTheory.RgUd.TP.Nil.Orb.Asm.t2SpaceLocalField
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Nil.Orb.Asm
theorem _root_.solution (t : kˣ) {q : Sp k n} (hq : q ∈ NB Z ×ˢ (Set.univ : Set (Fin n → k))) :
    hom t q ∈ NB Z ×ˢ (Set.univ : Set (Fin n → k)) := by
  refine ⟨⟨fun a ha => ?_, hq.1.2.smul _⟩, mem_univ _⟩
  show a * ((t : k) • q.1) = (t : k) • q.1 * a
  rw [mul_smul_comm, smul_mul_assoc, hq.1.1 a ha]
end PositivityTheory.RgUd.TP.Nil.Orb.Asm
