-- Prove2me | solution 1 for GlobalTheory.SmGL.SphCompletion.exists_fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:33:22.701391+00:00
-- url     : https://prove2.me/submissions/ef8b59f4-7512-4056-af24-2175bdc0195c

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaHalfMulUnrTorus
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_69.hex_68.Thm_GlobalTheory_SmGL_parInd_law


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel MeasureTheory NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.SphCompletion
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
open ValuativeRel MeasureTheory NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.SmGL.SphCompletion
namespace _root_.GlobalTheory.SmGL.SphCompletion
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ} (χ : Fin n → kˣ →* ℂˣ)
    (φ : GL (Fin n) k → ℂ) :
    (∃ f ∈ _root_.GlobalTheory.PRep.fixed (_root_.GlobalTheory.SmGL.prinSeries χ)
        (_root_.GlobalTheory.SplitWeil.KO k (Fin n)), f.1.1 = φ) ↔
      (∀ (b : _root_.GlobalTheory.SmGL.borel k (Fin n)) g, φ (b * g) =
        (_root_.GlobalTheory.SmGL.deltaHalf k (fun _ : Fin n => Unit)
            (_root_.GlobalTheory.SmGL.leviProj _ (_root_.GlobalTheory.SmGL.points (Fin n)) b) : ℂ) •
          ((_root_.GlobalTheory.SmGL.ofChar (_root_.GlobalTheory.SmGL.torusChar χ)).comp
              (_root_.GlobalTheory.SmGL.leviTorus k (Fin n)).symm.toMonoidHom)
            (_root_.GlobalTheory.SmGL.leviProj _ (_root_.GlobalTheory.SmGL.points (Fin n)) b) (φ g)) ∧
      ∀ g ∈ _root_.GlobalTheory.SplitWeil.KO k (Fin n), ∀ x, φ (x * g) = φ x := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [_root_.GlobalTheory.LGrp.mem_fixed] at hf
    refine ⟨fun b g => _root_.GlobalTheory.SmGL.parInd_law _ _ f b g, fun g hg x => ?_⟩
    have := congrArg (fun f' => f'.1.1 x) (hf g hg)
    exact (_root_.GlobalTheory.SmGL.parInd_apply _ _ g x f).symm.trans this
  · rintro ⟨hlaw, hinv⟩
    let f₀ : _root_.GlobalTheory.PRep.indSpace (_root_.GlobalTheory.SmGL.parab k (_root_.GlobalTheory.SmGL.points (Fin n)))
        ((_root_.GlobalTheory.SmGL.twist
          ((_root_.GlobalTheory.SmGL.ofChar (_root_.GlobalTheory.SmGL.torusChar χ)).comp
            (_root_.GlobalTheory.SmGL.leviTorus k (Fin n)).symm.toMonoidHom)
          (_root_.GlobalTheory.SmGL.deltaHalf k (fun _ : Fin n => Unit))).comp
          (_root_.GlobalTheory.SmGL.leviProj k (_root_.GlobalTheory.SmGL.points (Fin n)))) :=
      ⟨φ, fun b g => hlaw b g⟩
    have hfix : ∀ g ∈ _root_.GlobalTheory.SplitWeil.KO k (Fin n),
        _root_.GlobalTheory.PRep.ind _ _ g f₀ = f₀ := fun g hg => by
      ext x
      exact hinv g hg x
    have hsm : f₀ ∈ _root_.GlobalTheory.PRep.smoothPart (_root_.GlobalTheory.PRep.ind _ _) := by
      apply _root_.GlobalTheory.SmGL.mem_smoothPart_of_nhds
      refine Filter.mem_of_superset
        (_root_.GlobalTheory.SplitFlip.isOpen_KO.mem_nhds (_root_.GlobalTheory.SplitWeil.KO k (Fin n)).one_mem)
        fun g hg => hfix g hg
    refine ⟨⟨f₀, hsm⟩, ?_, rfl⟩
    rw [_root_.GlobalTheory.LGrp.mem_fixed]
    intro g hg
    ext x
    exact (_root_.GlobalTheory.SmGL.parInd_apply _ _ g x _).trans (hinv g hg x)
end _root_.GlobalTheory.SmGL.SphCompletion
end GlobalTheory.SmGL.SphCompletion
