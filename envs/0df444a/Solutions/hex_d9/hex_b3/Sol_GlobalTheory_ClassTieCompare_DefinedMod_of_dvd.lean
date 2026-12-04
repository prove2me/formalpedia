-- Prove2me | solution 1 for GlobalTheory.ClassTieCompare.DefinedMod.of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:25:57.351813+00:00
-- url     : https://prove2.me/submissions/4503d696-0440-4e08-a343-261109dfe857

import Mathlib
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_16.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfGeometricCovers
import Definitions.hex_5e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureEmbeddingCoverComp
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
import Definitions.hex_ad.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_XiZeroImPos
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SecBCAndCuspBC
import Definitions.hex_db.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_UnimodularStandardLattice
import Definitions.hex_10.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFirstOfSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.ClassTieCompare
open Formalism.L2.Pj NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.ComplexResidueRing GlobalTheory.IndefiniteRowSideFullHecke.UnitaryDeterminantRoot GlobalTheory.IndefiniteRowSideFullHecke.HalfGeometricCovers
open GlobalTheory.XiDetCompare (Reads TrivRat TrivFix XiValC XiValAtC embOf Reaches)
open Formalism.L2.PjFree (Unf.ofPj)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) {n : ℕ}
variable {H} {Dw : Datum H} {l : Level H} {c : Coeff l}
namespace GlobalTheory.ClassTieCompare
namespace DefinedMod
theorem _root_.solution {χ : (AE D)ˣ →* Circle} {m m' : ℕ} (h : DefinedMod χ m) (hd : m ∣ m') : DefinedMod χ m' := by
  intro x hx h1
  refine h x hx (AddSubgroup.closure_mono ?_ h1)
  rintro _ ⟨a, ha, o, ho, rfl⟩
  exact ⟨a, ha, o, Ideal.span_singleton_le_span_singleton.2 (Nat.cast_dvd_cast hd) ho, rfl⟩
end DefinedMod
end GlobalTheory.ClassTieCompare
