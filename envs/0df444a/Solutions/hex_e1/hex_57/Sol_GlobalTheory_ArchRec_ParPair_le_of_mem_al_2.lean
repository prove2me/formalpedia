-- Prove2me | solution 2 for GlobalTheory.ArchRec.ParPair.le_of_mem_al
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:46:29.852527+00:00
-- url     : https://prove2.me/submissions/61152486-00f4-4da2-9b52-537f7fc0b457

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParameters
import Theorems.hex_68.hex_81.Thm_GlobalTheory_ArchRec_ParPair_lamAt_tail
import Theorems.hex_53.hex_c0.Thm_GlobalTheory_ArchRec_ParPair_lamAt_le_of_le
import Theorems.hex_e4.hex_5d.Thm_GlobalTheory_ArchRec_ParPair_mem_al

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open Formalism.L2.NTheta
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.ParPair
variable {R : Ranks} (h : HCParam R)
variable (i : Fin R.m)
namespace GlobalTheory.ArchRec.ParPair
theorem _root_.solution {x : ℚ} (hx : x ∈ al h i) : h.e i - h.b i ≤ x := by
  obtain ⟨n, hn, rfl⟩ := (mem_al h i).1 hx
  have hk := R.m_add_three_le_k
  have hi := i.2
  have h1 := lamAt_tail h (R.k + i - 1) i (by omega)
  have h2 := lamAt_le_of_le h (a := n) (b := R.k + i - 1) (by omega) (by unfold Ranks.r; omega)
  linarith
end GlobalTheory.ArchRec.ParPair
