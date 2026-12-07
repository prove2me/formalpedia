-- Prove2me | solution 1 for GlobalTheory.WeilAtPlace.weilDatum_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:49:47.025584+00:00
-- url     : https://prove2.me/submissions/58262be1-f082-4925-8bc2-ebc1f2a80328

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeilRepEqLatticeIntertwinerMulCharacter
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFixesVacuumNonSplitPlaceUnramifiedStatement
import Definitions.hex_fd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialRatAndSplit
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_fd.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateSplittingUnramifiedHyperspecialFix
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_1d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfHeckeCharUnramifi
import Definitions.hex_37.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalVacuumOfIsLatticeVacuumCoprimeLevel
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Theorems.hex_9d.hex_38.Thm_GlobalTheory_WeilAtPlace_isSelfDualC_frameLat
import Theorems.hex_71.hex_35.Thm_GlobalTheory_WeilAtPlace_exists_nu
import Theorems.hex_5a.hex_5c.Thm_GlobalTheory_WeilAtPlace_scalar_split
import Theorems.hex_20.hex_cc.Thm_GlobalTheory_WeilAtPlace_nu_eq_one
import Theorems.hex_6b.hex_05.Thm_GlobalTheory_WeilAtPlace_unramAt_of_unrAt
import Theorems.hex_f3.hex_c9.Thm_GlobalTheory_WeilAtPlace_exists_isIdemAt_of_split
import Theorems.hex_9a.hex_25.Thm_GlobalTheory_WeilAtPlace_exists_nonSplit_of_inert
import Theorems.hex_b6.hex_15.Thm_GlobalTheory_WeilAtPlace_isDetAt_eq_locIdele
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_69.hex_e9.Thm_GlobalTheory_AdelicU_Supp_suppF_iff_of_isPrimeIdem
import Theorems.hex_97.hex_cb.Thm_GlobalTheory_FinWeilForm_exists_isDetAt
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_IdemSupport_mem_GfC_of_suppF
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_IdemSupport_place_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_ec.hex_40.Thm_GlobalTheory_UnramOver_unramAt_of_unrAt
import Theorems.hex_e7.hex_e1.Thm_GlobalTheory_WeilUniq_exists_isDetAt
import Theorems.hex_53.hex_88.Thm_GlobalTheory_WeilUniq_scalar_split
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO
open GlobalTheory GlobalTheory.WeilAtPlace
variable {D : D7}
namespace GlobalTheory.WeilAtPlace
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeilDatumO ψ S T χS χT om → ∀ (hψ : IsStdChar D ψ (-1)) (lam : ℕ →* ℂ) (w₀ : 𝓞 D.host.E) (Om : GA D S × GA D T →* Module.End ℂ (GlobalTheory.FinWeilO.thetaSub ψ S T)), GlobalTheory.FinWeilO.IsLatRep hψ.1 (frameLat S) (frameLat T) w₀ lam Om → GlobalTheory.FinWeil.GoodNorm (GlobalTheory.FinWeil.sgO D) lam → (∀ n : ℕ, n ≠ 0 → (∀ q : ℕ, q.Prime → Formalism.MainNotions.StandardLatticesGL3.InertQ D q → ¬ q ∣ n) → lam n = (Real.sqrt n : ℂ)) → ∀ (v : HeightOneSpectrum (𝓞 D.host.F)) (w : HeightOneSpectrum (𝓞 D.host.E)) (h : w.under (𝓞 D.host.F) = v) (a : Gv T v) (f : GlobalTheory.FinWeilO.thetaSub ψ S T), (IsSplit (E := D.host.E) v → om (1, embV T v a) f = ((locChar χS w (Matrix.GeneralLinearGroup.det (locMat D.sp.cm.sig T.gram h a)) : ℂˣ) : ℂ) • (Om (1, embV T v a) f : WO S T → ℂ)) ∧ (IsInertAt D.host.F D.host.E v w → UnrAt χS w → UnrAt χT w → om (1, embV T v a) f = (Om (1, embV T v a) f : WO S T → ℂ)) := by
  intro D ψ S T χS χT om hW hψ lam w₀ Om hL hlam hsq v w h a f
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.IdemSupport.exists_comp D
  obtain ⟨ν, hν⟩ := exists_nu hψ hW hL hlam
  refine ⟨fun hs => ?_, fun hi uS uT => ?_⟩
  · obtain ⟨e, he⟩ := exists_isIdemAt_of_split hs h
    have hP : IsPrimeIdem w e (e + cA D e) := Or.inl ⟨he, rfl⟩
    have hsu : SuppAt e T (embV T v a) := (Supp.suppF_iff_of_isPrimeIdem T hP h _).2 ⟨a, rfl⟩
    obtain ⟨-, -, v', ε', hε', hsum⟩ := id he.1
    have hk : embV T v a ∈ GfC T := GlobalTheory.IdemSupport.mem_GfC_of_suppF T (f := e + cA D e)
      (by rw [hsum]; exact (GlobalTheory.IdemSupport.place_comp hΦ hε').1) hsu
    obtain ⟨y, hy⟩ := GlobalTheory.FinWeilForm.exists_isDetAt he.1 T (embV T v a)
    have hc := scalar_split hψ hW hL hsq he.1 hsu hy (hν _ hk)
    have e3 := isDetAt_eq_locIdele h hP he.1.1 a hy
    have e6 := hν _ hk f.1 f.2
    rw [hc, e3] at e6
    exact e6
  · obtain ⟨ε, hns, hp⟩ := exists_nonSplit_of_inert hi h
    have hsu : SuppPl ε T (embV T v a) := (Supp.suppF_iff_of_isPrimeIdem T hp h _).2 ⟨a, rfl⟩
    have hk : embV T v a ∈ GfC T :=
      GlobalTheory.IdemSupport.mem_GfC_of_suppF T (GlobalTheory.IdemSupport.place_comp hΦ hns.1).1 hsu
    have e1 := nu_eq_one hψ hW (isSelfDualC_frameLat S) (isSelfDualC_frameLat T) hL hν hns
      (unramAt_of_unrAt hp uS) (unramAt_of_unrAt hp uT) hsu
    have e2 := hν _ hk f.1 f.2
    rw [e1, Circle.coe_one, one_smul] at e2
    exact e2
end GlobalTheory.WeilAtPlace
