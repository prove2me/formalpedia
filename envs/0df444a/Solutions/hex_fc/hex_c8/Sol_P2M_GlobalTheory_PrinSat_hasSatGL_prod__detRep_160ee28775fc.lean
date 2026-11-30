-- Prove2me | solution 1 for P2M_GlobalTheory_PrinSat_hasSatGL_prod__detRep_160ee28775fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:58:49.603942+00:00
-- url     : https://prove2.me/submissions/271feebe-6ffa-4f60-9554-f48cf4ac8010

import Mathlib
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalSeriesAppendEquivParabolicProduct
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesSatakeParameters
import Theorems.hex_4d.hex_43.Thm_GlobalTheory_PrinSat_hasSatGL_prinSeries
import Theorems.hex_d5.hex_25.Thm_GlobalTheory_PrinSat_hasSatGL_of_equiv
import Theorems.hex_c4.hex_9f.Thm_GlobalTheory_PrinSat_eq_unrChar_of_ord
import Theorems.hex_19.hex_24.Thm_GlobalTheory_PrinSat_ord_unif
import Theorems.hex_11.hex_80.Thm_GlobalTheory_PrinSat_univ_map_two
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d1.hex_c3.Thm_GlobalTheory_SmGL_PrinProd_stage_one
import Theorems.hex_2c.hex_b0.Thm_GlobalTheory_SmGL_PrinProd_stage_two
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.PrinSat
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
    (μ₁ μ₂ : (w.adicCompletion E)ˣ →* ℂˣ), GlobalTheory.SplitWeil.IsUnram μ₁ → GlobalTheory.SplitWeil.IsUnram μ₂ →
    GlobalTheory.LFun.HasSatGL w (GlobalTheory.SmGL.prod₂ (GlobalTheory.SmGL.detRep (Fin 1) μ₁) (GlobalTheory.SmGL.detRep (Fin 1) μ₂))
      {μ₁ (Formalism.L2.Host.atFin w (Formalism.L2.Host.unif w)), μ₂ (Formalism.L2.Host.atFin w (Formalism.L2.Host.unif w))} := by
  intro E _ _ w μ₁ μ₂ h1 h2
  have e1 := GlobalTheory.PrinSat.eq_unrChar_of_ord h1 (GlobalTheory.PrinSat.ord_unif w)
  have e2 := GlobalTheory.PrinSat.eq_unrChar_of_ord h2 (GlobalTheory.PrinSat.ord_unif w)
  obtain ⟨E1⟩ := GlobalTheory.SmGL.PrinProd.stage_one (fun _ : Fin 1 => μ₁) (fun _ : Fin 1 => μ₂)
  obtain ⟨E2⟩ := GlobalTheory.SmGL.PrinProd.stage_two (fun _ : Fin 1 => μ₁) (fun _ : Fin 1 => μ₂)
  let T := (GlobalTheory.LocGL.prod₂Equiv (GlobalTheory.PrinSat.oneEquiv μ₁ (GlobalTheory.SmGL.isSmoothChar_of_isUnram h1))
    (GlobalTheory.PrinSat.oneEquiv μ₂ (GlobalTheory.SmGL.isSmoothChar_of_isUnram h2))).trans (E1.trans E2)
  have hA : Fin.append (fun _ : Fin 1 => μ₁) (fun _ : Fin 1 => μ₂) = fun i =>
      GlobalTheory.SmGL.unrChar (w.adicCompletion E) (![μ₁ (Formalism.L2.Host.atFin w (Formalism.L2.Host.unif w)),
        μ₂ (Formalism.L2.Host.atFin w (Formalism.L2.Host.unif w))] i) := by
    funext i
    fin_cases i
    · exact e1
    · exact e2
  have key := GlobalTheory.PrinSat.hasSatGL_prinSeries w ![μ₁ (Formalism.L2.Host.atFin w (Formalism.L2.Host.unif w)),
    μ₂ (Formalism.L2.Host.atFin w (Formalism.L2.Host.unif w))]
  rw [GlobalTheory.PrinSat.univ_map_two, ← hA] at key
  exact GlobalTheory.PrinSat.hasSatGL_of_equiv T key
end GlobalTheory.PrinSat
