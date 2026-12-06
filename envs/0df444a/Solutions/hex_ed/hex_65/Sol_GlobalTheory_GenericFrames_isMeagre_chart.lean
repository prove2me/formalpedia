-- Prove2me | solution 1 for GlobalTheory.GenericFrames.isMeagre_chart
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:06:29.797654+00:00
-- url     : https://prove2.me/submissions/4ce4cb45-2c26-4122-bbd8-18f156add888

import Mathlib
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_25.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodEqTriangularOrthonormal
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Definitions.hex_c2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsHolomorphicPeriodsAdapted
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPeriodMulVec
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableFlagSpaceAtlasStatement
import Definitions.hex_f7.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsComponentOfModelChartsStatement
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableHolomorphicFamiliesSmoothStatement
import Definitions.hex_3c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodCoordinatesFramesLiftTendstoStatement
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_Frames_frMap_unique_refl_iff
import Theorems.hex_75.hex_73.Thm_GlobalTheory_GenericFrames_isMeagre_family
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_06.hex_44.Thm_GlobalTheory_T_exists_countable_holomorphic_families_smooth
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology Filter ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.Reg
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.GenericFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
theorem solution (U : Formalism.L2.PjFree.Unf Xo c σ r) (hσ : Formalism.L2.PjFree.GoodEmb c σ)
    (hU : Formalism.L2.PjFree.IsUnf U) (k : U.Comp) {h : GenFrEx Xo c} (C : FChart h) :
    IsMeagre {x | ∃ hx : x ∈ (U.X k).dom, ∃ (ψ : C.R →ₐ[c.F] CAt σ) (z : FrPt Xo c (CAt σ)) (t : Ix Dw → (CAt σ)ˣ),
      FrMap ψ C.y z ∧ FrBor t z (U.un k ⟨x, hx⟩) ∧ ¬ Function.Injective ψ} := by
  classical
  obtain ⟨hL, -, -, -⟩ := evLaws_genFr_atlas E H Dw l Xo c
  obtain ⟨-, -, hinv, -⟩ := GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H Dw l Xo c (CAt σ)
  letI : Field (CAt σ) := inferInstanceAs (Field ℂ)
  haveI := C.sm
  haveI : Countable c.F := Countable.of_equiv _ (Module.finBasis ℚ c.F).equivFun.toEquiv.symm
  haveI : Countable C.R := by
    obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType c.F C.R)
    haveI : Countable (MvPolynomial (Fin n) c.F) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp))
    exact hf.countable
  rcases Set.eq_empty_or_nonempty {x | ∃ hx : x ∈ (U.X k).dom, ∃ (ψ : C.R →ₐ[c.F] CAt σ) (z : FrPt Xo c (CAt σ))
      (t : Ix Dw → (CAt σ)ˣ), FrMap ψ C.y z ∧ FrBor t z (U.un k ⟨x, hx⟩) ∧ ¬ Function.Injective ψ} with
    h0 | ⟨-, -, ψ₀, -⟩
  · rw [h0]
    exact IsMeagre.empty
  obtain ⟨ι, _, m, B, φ, hB, hφσ, hd, hcov, hne⟩ := GlobalTheory.T.exists_countable_holomorphic_families_smooth c.F C.R σ
  let φ' : ∀ i, (Fin (m i) → ℂ) → (C.R →ₐ[c.F] CAt σ) := fun i b =>
    if hb : b ∈ B i then
      { (show C.R →+* CAt σ from φ i b) with commutes' := fun a => RingHom.congr_fun (hφσ i b hb) a }
    else ψ₀
  have hφ' : ∀ i, ∀ b ∈ B i, ∀ a, Formalism.L2.PjFree.toC (φ' i b a) = φ i b a := by
    intro i b hb a
    simp only [φ', dif_pos hb]
    rfl
  choose z hz using fun i b => hL.bc _ _ (φ' i b) C.y
  have key := fun (i : ι) (a : {a : C.R // a ≠ 0}) => isMeagre_family U hσ hU k C.y (φ' i) (z i) (hB i)
    (fun a => (hd i a).congr fun b hb => hφ' i b hb a) (fun b _ => hz i b)
    (fun b _ b' _ t ht => C.mono (CAt σ) _ _ _ _ t (hz i b) (hz i b') ht) a.1
    (fun b hb => ((hne i b hb a.1 a.2).and_eventually ((hB i).mem_nhds hb)).mono fun b' hb' => by
      rw [hφ' i b' hb'.2]
      exact hb'.1)
  refine (isMeagre_iUnion fun i => isMeagre_iUnion fun a => key i a).mono ?_
  rintro x ⟨hx, ψ, w, t, hw, ht, hni⟩
  obtain ⟨i, b, hb, e⟩ := hcov (ψ.toRingHom : C.R →+* ℂ) (RingHom.ext fun a => ψ.commutes a)
  have e' : φ' i b = ψ := AlgHom.ext fun a => by
    have := hφ' i b hb a
    rw [e] at this
    exact this
  obtain rfl : w = z i b := (GlobalTheory.Frames.frMap_unique_refl_iff E H Dw l Xo c _ _ ψ C.y).1 _ _ hw (e' ▸ hz i b)
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨a, ha0, ha⟩ := hni
  refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨⟨a, ha⟩, hx, b, hb, ?_, _, hinv _ _ _ ht⟩⟩
  rw [e']
  exact ha0
