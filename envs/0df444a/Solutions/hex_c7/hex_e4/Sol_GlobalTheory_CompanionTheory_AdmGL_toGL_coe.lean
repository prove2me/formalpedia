-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdmGL.toGL_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:14:11.423369+00:00
-- url     : https://prove2.me/submissions/45838b18-7fb7-4080-9785-ffb8f0144b04

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_92.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfLinearReductive
import Definitions.hex_7c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleUnitaryIrreducibleRep
import Definitions.hex_2a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaOfLinearReductive
import Definitions.hex_b7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlkConjTranspose
import Definitions.hex_ff.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSetOfDetLineEqZero
import Definitions.hex_a2.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalIsoPartOfSimple
import Definitions.hex_b4.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFinite
import Theorems.hex_a7.hex_b2.Thm_GlobalTheory_CompanionTheory_AdmGL_coe_toGL
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_63.hex_32.Thm_GlobalTheory_SchurProjCompare_IsCyclic_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmGL
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a n : ℕ}
namespace GlobalTheory.CompanionTheory.AdmGL
theorem _root_.solution (u : GL (Fin a) (ι → ℂ)) : toGL (u : Matrix (Fin a) (Fin a) (ι → ℂ)) = u :=
  Units.ext (coe_toGL u.isUnit)
end GlobalTheory.CompanionTheory.AdmGL
