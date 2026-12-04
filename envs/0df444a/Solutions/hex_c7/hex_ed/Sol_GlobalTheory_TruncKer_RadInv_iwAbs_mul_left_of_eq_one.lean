-- Prove2me | solution 1 for GlobalTheory.TruncKer.RadInv.iwAbs_mul_left_of_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:20:23.849897+00:00
-- url     : https://prove2.me/submissions/34e5e202-308d-450a-82f3-b596dfd3f003

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyUnipotentInvariant
import Theorems.hex_c7.hex_48.Thm_GlobalTheory_Doubling_iwAbs_mul_of_triv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab unipRad IsIsotropic diagH)
open scoped NNReal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TruncKer GlobalTheory.TruncKer.RadInv
namespace GlobalTheory.TruncKer.RadInv
theorem _root_.solution {G : Type} [Group G] {P : Subgroup G} {δ : P →* ℝ≥0} {K : Subgroup G}
    (h : ∀ p : P, (p : G) ∈ K → δ p = 1) (p : P) (hp : δ p = 1) (g : G) :
    Doubling.iwAbs δ K (p * g) = Doubling.iwAbs δ K g := by
  by_cases hg : ∃ p' : P, ∃ k ∈ K, g = p' * k
  · obtain ⟨p', k, hk, rfl⟩ := hg
    rw [← mul_assoc, ← Subgroup.coe_mul, Doubling.iwAbs_mul_of_triv h _ hk, Doubling.iwAbs_mul_of_triv h _ hk,
      map_mul, hp, one_mul]
  · have hg' : ¬ ∃ p' : P, ∃ k ∈ K, (p : G) * g = p' * k := by
      rintro ⟨p', k, hk, e⟩
      exact hg ⟨p⁻¹ * p', k, hk, by rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← e, inv_mul_cancel_left]⟩
    unfold Doubling.iwAbs
    rw [dif_neg hg, dif_neg hg']
end GlobalTheory.TruncKer.RadInv
