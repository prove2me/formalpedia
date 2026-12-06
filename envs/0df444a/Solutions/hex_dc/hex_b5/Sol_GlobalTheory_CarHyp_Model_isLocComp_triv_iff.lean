-- Prove2me | solution 1 for GlobalTheory.CarHyp.Model.isLocComp_triv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:14.109065+00:00
-- url     : https://prove2.me/submissions/1fa17f4e-97ed-44b9-8236-b1a07ffff620

import Mathlib
import Definitions.hex_2c.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiAboveLHyp_dc34e24a8da0dec5
import Definitions.hex_79.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DualIsConjOfIsCsd_cc7e0bf2c57fe70a
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleConjOfTraceEqual
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Definitions.hex_61.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterInvariantUnderConjugation
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a8.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLocCompTrivIff_a0637ddb46c00027
import Theorems.hex_dd.hex_3e.Thm_GlobalTheory_CarHyp_Model_locRep_triv
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CarHyp GlobalTheory.CarHyp.Model
open GlobalTheory.TheRec
variable {E : Type} (Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {a : ℕ}
namespace GlobalTheory.CarHyp.Model
theorem _root_.solution {w : HeightOneSpectrum (𝓞 E)} (σ : SmIrr (GL (Fin 1) (w.adicCompletion E))) :
    (CuspSub.triv E le_rfl).IsLocComp w σ ↔ ∀ g v, σ.ρ g v = v := by
  constructor
  · rintro ⟨f, h0, hf⟩ g v
    have hinj : Function.Injective f := by
      rcases ((isIrreducible_iff _).1 σ.irred).2 (LinearMap.ker f) (fun g v hv => by
        rw [LinearMap.mem_ker] at hv ⊢; rw [hf, hv, map_zero]) with h | h
      · exact LinearMap.ker_eq_bot.1 h
      · exact absurd (LinearMap.ker_eq_top.1 h) h0
    exact hinj ((hf g v).trans (locRep_triv w g _))
  · intro H
    have := ((isIrreducible_iff _).1 σ.irred).1
    obtain ⟨v, hv⟩ := exists_ne (0 : σ.V)
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
    let φ : (CuspSub.triv E (le_refl 1)).V := ⟨oneFn E 1, Submodule.mem_span_singleton_self _⟩
    refine ⟨f.smulRight φ, fun e => ?_, fun g v => by rw [H, locRep_triv]⟩
    have h1 := congrArg Subtype.val (LinearMap.congr_fun e v)
    exact (smul_ne_zero hf oneFn_ne_zero) h1
end GlobalTheory.CarHyp.Model
