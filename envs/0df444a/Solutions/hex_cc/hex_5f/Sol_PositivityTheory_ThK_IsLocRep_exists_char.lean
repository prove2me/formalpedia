-- Prove2me | solution 1 for PositivityTheory.ThK.IsLocRep.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:08:02.137712+00:00
-- url     : https://prove2.me/submissions/48e76c3c-cfca-416e-b713-2619697335a0

import Definitions.hex_4f.hex_77.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_CompDef
import Definitions.hex_ff.hex_29.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsEigenLift
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {om : Rep σ X W} {v : Pl F}
  {ω : UA σ X.J × UA σ W.J → Module.End ℂ (Fn F n d v)} {ρ : Matrix (Fin n) (Fin d) (AE F E) → Module.End ℂ (Fn F n d v)}
namespace PositivityTheory.ThK
namespace IsLocRep
theorem _root_.solution (L : IsLocRep M ψ om v ω ρ) {φ} (hφ : φ ∈ SB _) (h0 : φ ≠ 0)
    (h : ∀ k ∈ KAt σ W v, ∃ c : ℂ, Acts (evFin F v) (om (1, k)) φ (c • φ)) :
    ∃ c : KSub σ W v →* ℂˣ, ∀ k : KSub σ W v, ω (1, k.1) φ = (c k : ℂ) • φ := by
  choose c hc using h
  have hc' : ∀ k : KSub σ W v, ω (1, k.1) φ = c k.1 k.2 • φ := fun k =>
    ((L.acts 1 (one_mem_UAt X v) k.1 k.2.1 φ hφ _).1 (hc k.1 k.2)).symm
  let c₀ : KSub σ W v →* ℂ :=
    { toFun := fun k => c k.1 k.2
      map_one' := smul_left_injective ℂ h0 (by
        change _ • φ = (1 : ℂ) • φ
        rw [← hc' 1, one_smul]; exact L.one φ hφ)
      map_mul' := fun a b => smul_left_injective ℂ h0 (by
        change _ • φ = (_ * _) • φ
        rw [← hc' (a * b), Subgroup.coe_mul, L.mulW a.2.1 b.2.1 hφ, hc' b, map_smul, hc' a, smul_smul, mul_comm]) }
  exact ⟨c₀.toHomUnits, hc'⟩
end IsLocRep
end PositivityTheory.ThK
