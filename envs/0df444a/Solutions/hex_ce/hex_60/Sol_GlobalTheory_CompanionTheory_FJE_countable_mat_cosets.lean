-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FJE.countable_mat_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:41:03.416552+00:00
-- url     : https://prove2.me/submissions/d22cdf48-97e6-42a3-8c6f-7b542717afac

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d7.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumMeas
import Definitions.hex_27.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountableMatricesAndCosets
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_26.hex_36.Thm_GlobalTheory_AdelicU_range_ratEmb
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FJE
namespace GlobalTheory.CompanionTheory.FJE
theorem _root_.solution : ∀ (D : D7) (a b : ℕ), Countable (Matrix (Fin a) (Fin b) D.host.E) ∧ Countable (GlobalTheory.Eis.Cosets (P D b) (GF D b)) := by
  intro D a b
  have hE : Countable D.host.E := (Module.finBasis ℚ D.host.E).equivFun.injective.countable
  refine ⟨inferInstanceAs (Countable (Fin a → Fin b → D.host.E)), ?_⟩
  have hM : Countable (Matrix (Fin (b + b)) (Fin (b + b)) D.host.E) :=
    inferInstanceAs (Countable (Fin (b + b) → Fin (b + b) → D.host.E))
  have hGL : Countable (GL (Fin (b + b)) D.host.E) :=
    (Units.val_injective (α := Matrix (Fin (b + b)) (Fin (b + b)) D.host.E)).countable
  have hG : Countable (GF D b) := by
    have hR : Countable (GRat D.sp.cm.sig (Jst D b)) := by
      unfold GRat
      exact Subtype.val_injective.countable
    show Countable (ratPts D.sp.cm.sig (Jst D b))
    rw [← range_ratEmb]
    exact (Set.countable_range (ratEmb D.sp.cm.sig (Jst D b))).to_subtype
  exact Quotient.countable
end GlobalTheory.CompanionTheory.FJE
