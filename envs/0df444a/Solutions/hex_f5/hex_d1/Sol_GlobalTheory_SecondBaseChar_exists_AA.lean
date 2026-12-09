-- Prove2me | solution 1 for GlobalTheory.SecondBaseChar.exists_AA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T00:04:23.919635+00:00
-- url     : https://prove2.me/submissions/6a8e93b5-a8a3-4718-9341-768cb35cfc84

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_9d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselSecondBasePointCharacterTrivialDepthLattic
import Theorems.hex_fb.hex_a9.Thm_GlobalTheory_SecondBaseChar_ideals_ne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_be.hex_8a.Thm_GlobalTheory_FunObj_Good_badInt_notMem
import Theorems.hex_31.hex_5c.Thm_GlobalTheory_HalfCompare_mem_of_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.SecondBaseChar
open GlobalTheory.StdFrames (cpt)
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.SecondBaseChar
theorem _root_.solution {μ₀ : T} (hL : L.Is μ₀) (hq : OffQ D) (G : GridData L sc) {Q : HeightOneSpectrum (𝓞 D.host.E)}
    (hQ : Q ∈ G.pl.W0) : ∃ c : 𝓞 D.host.E, algebraMap _ D.host.E c ∈ D.host.AA ∧ c ∉ Q.asIdeal := by
  classical
  have hb := Good.badInt_notMem hL (G := G) (t := μ₀) hq (fun P hP => absurd
    (show (L.xiH μ₀).UnrAt P by rw [hL.xi_base]; exact fun x _ => rfl) ((hL.Q_ram μ₀ P).2 (Or.inl hP)))
    (Finset.mem_union_left _ hQ)
  refine ⟨((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E), ?_,
    fun h => hb (GlobalTheory.HalfCompare.mem_of_dvd h (Dvd.intro_left _ rfl))⟩
  have h1 : ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∈ D.host.ccE := by
    have := Ideal.mem_map_of_mem (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) (Ideal.absNorm_mem D.host.ccK)
    rwa [map_natCast] at this
  have h0 : ((D.host.𝔟 : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) ≠ 0 := fun h => by
    apply (ideals_ne D).2.1
    rw [Host.AA, Host.AA0, h, _root_.inv_zero, mul_zero]
  have h2 : (1 : D.host.E) ∈ D.host.AA0 := by
    rw [Host.AA0, FractionalIdeal.mem_inv_iff h0]
    intro y hy
    rw [one_mul]
    exact FractionalIdeal.coeIdeal_le_one hy
  have h3 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 D.host.E)⁰ h1) h2
  rwa [mul_one] at h3
end GlobalTheory.SecondBaseChar
