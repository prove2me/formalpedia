-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.props.isLat_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:00:15.887981+00:00
-- url     : https://prove2.me/submissions/a7bbb72f-34d6-41ef-8106-022733392cc7

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Definitions.hex_0c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPsdIsotropicRadicalStatement
import Definitions.hex_93.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_TwistedKernels_TwKerColElStable
import Theorems.hex_3a.hex_1a.Thm_PositivityTheory_RgUd_Form_U_Atom_isCompact_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.props
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.U.Atom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.props
theorem _root_.solution {A A' : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (hA' : IsLat A') : IsLat (A ⊔ A') :=
  ⟨isCompact_sup A A' hA.1 hA'.1, AddSubgroup.isOpen_mono le_sup_left hA.2⟩
end PositivityTheory.RgUd.Form.LeviSmoothness.props
