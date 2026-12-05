-- Prove2me | solution 1 for GlobalTheory.ArchRec.ParPair.far
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:52:11.740764+00:00
-- url     : https://prove2.me/submissions/b462fea0-6886-48ea-8c25-59166bffbb87

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParameters
import Theorems.hex_87.hex_c5.Thm_GlobalTheory_ArchRec_ParPair_al_far
import Theorems.hex_77.hex_e1.Thm_GlobalTheory_ArchRec_ParPair_de_far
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
theorem solution {x : ℚ} (hx : x ∈ al h i ++ [] ++ [] ++ de h i) : ((R.t : ℚ) + 3) / 2 ≤ |x| := by
  simp only [List.append_nil, List.mem_append] at hx
  rcases hx with hx | hx
  · exact (al_far h i hx).trans (le_abs_self x)
  · exact (de_far h i hx).trans (neg_le_abs x)
