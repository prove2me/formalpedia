-- Prove2me | solution 1 for GlobalTheory.LiftScalarL.primeToHost_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:18:31.450567+00:00
-- url     : https://prove2.me/submissions/71a1660b-26a7-495f-beb9-cb7da9e5b10a

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralTsumOfFactor
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimeToHostCore
import Theorems.hex_3e.hex_85.Thm_GlobalTheory_LiftScalarL_g_mem_core
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LiftScalarL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
open GlobalTheory.Survey.LevelVectorSizeBounds GlobalTheory.BaseScalar
namespace GlobalTheory.LiftScalarL
theorem _root_.solution {F : Face D A} (h : GlobalTheory.Hk3.Core R F) (hc : D.host.ccK = ⊤) (t : T) : PrimeToHost R t := by
  intro PP hP
  rw [hc, Ideal.absNorm_top, mul_one]
  rcases hP with hP | hP
  · obtain ⟨k, hk⟩ := g_mem_core R h hP
    have h1 : Nat.Coprime (D.host.g k) (D.host.QS * D.host.q * D.host.d) := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, D.ntypes.g_cond k, Nat.gcd_one_left]
    have h2 : Nat.Coprime (D.host.g k) (D.host.QS * D.host.q * D.host.d) := h1
    intro h3
    obtain ⟨x, y, hxy⟩ : IsCoprime ((D.host.g k : ℕ) : 𝓞 D.host.E) ((D.host.QS * D.host.q * D.host.d : ℕ) : 𝓞 D.host.E) := h2.cast
    exact PP.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (hxy ▸ PP.asIdeal.add_mem (PP.asIdeal.mul_mem_left _ hk) (PP.asIdeal.mul_mem_left _ h3)))
  · intro h3
    refine (h.lev.Q_off t PP hP).1 ?_
    rw [Nat.cast_mul _ D.sp.T]
    exact PP.asIdeal.mul_mem_right _ h3
end GlobalTheory.LiftScalarL
