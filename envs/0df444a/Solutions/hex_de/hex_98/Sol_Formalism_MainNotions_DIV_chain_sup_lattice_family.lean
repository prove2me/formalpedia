-- Prove2me | solution 1 for Formalism.MainNotions.DIV.chain_sup_lattice_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:24.393131+00:00
-- url     : https://prove2.me/submissions/6e147e5e-d12b-4f2e-b475-ba82a552c2af

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_9a.hex_67.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NoBoundaryComponentOfAbelianAtGenericPoints
import Definitions.hex_69.hex_c7.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutDivD
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Definitions.hex_38.hex_2f.Def_Formalism_SharpRestriction_Divisibility_IsotypicCorollary
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.DIV
theorem _root_.solution (T : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), Trip (Fm.D x i)) (Ob : WeightFamilies.ObjClass) (O8 : WeightAlgebra.ObjClass)
    (K : WeightAlgebra.KAdm) (H : WeightAlgebra.KHyp) (Ch Ah Cq Aq C2h A2 CR CH : ℝ)
    (s08b : WeightFamilies.PacketAlongFamilyInClass Ob K.CG K.AG K.CL K.AL K.CRm H.CK Ch Ah Cq Aq Fm CH)
    (s08 : WeightAlgebra.PeriodFamilyStatement O8 K H Ch Ah Cq Aq C2h A2 CR Fm CH)
    (ob : ∀ x hx i, Ob (Fm.L x i) (T x hx i).B)
    (o8 : ∀ x hx i, O8 (Fm.L x i) (T x hx i).B (T x hx i).P (T x hx i).W)
    (a14 : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, WeightAlgebra.adm1 (T x hx i).B ∧
      WeightAlgebra.adm2 (Fm.L x i) (T x hx i).W H.CA H.C1 H.A1 K.CG K.AG ∧ WeightAlgebra.adm3 (Fm.L x i) (T x hx i).W H.CA K.Cf K.Af ∧
      WeightAlgebra.ArchimedeanSignatureMatching (Fm.L x i) (T x hx i).W H.CA H.C1 H.A1 K.CW K.AW)
    (b1 : WeightFamilies.familyUnitInput Fm (fun x hx i => (T x hx i).B)) (b3 : WeightFamilies.FamilyAdmittedLemmaThree Fm (fun x hx i => (T x hx i).B))
    (bB : WeightFamilies.TransferenceTheoremCond) (bC : WeightFamilies.ChowlaSelbergFamily Fm) :
    WeightAlgebra.ConclusionF1 Fm (fun x hx i => (T x hx i).B) (fun x hx i => (T x hx i).P) (fun x hx i => (T x hx i).W) H C2h A2 CR := by
  obtain ⟨x0, a14⟩ := a14
  obtain ⟨⟨x1, p1⟩, p2, ⟨x3, p3⟩⟩ := s08b (fun x hx i => (T x hx i).B) ob
    ⟨b1, ⟨x0, fun x hr hx i => (a14 x hr hx i).2.1.2⟩, b3, bB, bC⟩
  refine s08 (fun x hx i => (T x hx i).B) (fun x hx i => (T x hx i).P) (fun x hx i => (T x hx i).W) o8
    ⟨max x0 (max x1 x3), fun x hr hx i => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨a1, a2, a3, a4⟩ := a14 x hr hx0 i
  exact ⟨a1, a2, a3, a4, p1 x hr hx1 i, p2 x hr i, p3 x hr hx3 i⟩
end Formalism.MainNotions.DIV
