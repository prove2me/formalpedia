-- Prove2me | solution 2 for GlobalTheory.LocWeil.mt_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:51:36.275756+00:00
-- url     : https://prove2.me/submissions/b04f54e3-bdef-48b5-8469-6604c332bdea

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_ca.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.MainNotions.KudlaSiegelWeil (Pl FinF FinE FF Over Split LocW Restr IntV)
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (ConjIsom basConj omTens toHom)
open Formalism.IndefR.Datum (IsHalf IsLatVac)
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LocWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (V : HSp D) (v : Pl D) (g : GA D V) :
    mt V (comp V v g) = idem D v • mt V g + (1 - idem D v) • (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold V.rank; first | rfl | omega | ring | norm_num | simp_all | grind)
