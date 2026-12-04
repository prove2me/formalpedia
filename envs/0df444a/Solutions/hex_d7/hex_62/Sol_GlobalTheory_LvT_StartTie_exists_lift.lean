-- Prove2me | solution 1 for GlobalTheory.LvT.StartTie.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:55:56.896858+00:00
-- url     : https://prove2.me/submissions/78fe32cd-cdf0-4cea-9882-ac7812bf75e3

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalDilatedClass
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StartTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
variable {X : Fields} {n : ℕ} {ST SG Q Q' : Finset (HeightOneSpectrum (𝓞 X.E))}
variable {T : ℕ} {y : Ys X n} {β : Type} [Fintype β] [DecidableEq β] {Λ : β → LevFam X.E X.K n SG}
  {Θ : β → LevQFam X.E X.K n Q} {pref : DecoF X.E n ST SG Q → Prop}
namespace GlobalTheory.LvT.StartTie
theorem _root_.solution {y' : Ys X n} (hy : ∀ N, y.ys N = {∅}) {Λ₁ Λ₂ : LevFam X.E X.K n SG} {Θ₁ : LevQFam X.E X.K n Q}
    {Θ₂ : LevQFam X.E X.K n Q'} (hΛ : Λ₁ = Λ₂) (h₁ : Θ₁ = LevQFam.top X.E X.K n Q) (h₂ : Θ₂ = LevQFam.top X.E X.K n Q')
    (g' : FrmG Λ₂ Θ₂) (p₀ p : PtY ST SG Q y) (p' : PtY ST SG Q' y') (h0 : p₀.1.1.deco = p'.1.1.deco)
    (h1 : p.1.1.deco = (FrmG.incl Λ₂ Θ₂ g' • p'.1.1).deco) :
    ∃ g : FrmG Λ₁ Θ₁, (ptYAct y Λ₁ Θ₁).smul g p₀ = p ∧ g.1 = g'.1 ∧
      Λ₁.chr g.2.1 * Θ₁.chr g.2.2 = Λ₂.chr g'.2.1 * Θ₂.chr g'.2.2 := by
  subst hΛ h₁ h₂
  have hd : p.1.1.deco = ((g'.1, (g'.2.1 : GLG X.E n SG)) : UF X.E n × GLG X.E n SG) • p₀.1.1.deco := by
    rw [h0]; exact h1
  have hc : ∀ P : Q, (p.1.1.fr P)⁻¹ * g'.1.1 * p₀.1.1.fr P ∈ GLint X.E n P.1 := fun P x => by
    have a1 := p.1.1.2 P ((p.1.1.fr P).symm (g'.1.1 (p₀.1.1.fr P x)))
    have a2 := p₀.1.1.2 P x
    refine a1.symm.trans (Iff.trans ?_ a2)
    show p.1.1.fr P ((p.1.1.fr P).symm (g'.1.1 (p₀.1.1.fr P x))) ∈ p.1.1.deco.1.at P.1 ↔ _
    rw [LinearEquiv.apply_symm_apply, hd]
    show _ ∈ Formalism.HermitianLatticesTheory.localization₂ P.1.asIdeal (Formalism.HermitianLatticesTheory.gmap g'.1.1 p₀.1.1.deco.1.N) ↔ _
    rw [mem_localization_gmap, LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨(g'.1, g'.2.1, ⟨fun P => ⟨_, hc P⟩, fun P _ => Subgroup.mem_top _⟩), ?_, rfl, ?_⟩
  · refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hd.symm ?_)) ?_)
    · funext P
      show g'.1.1 * p₀.1.1.fr P * ((p.1.1.fr P)⁻¹ * g'.1.1 * p₀.1.1.fr P)⁻¹ = p.1.1.fr P
      group
    · have a1 := p.2
      have a2 := ((ptYAct y Λ₁ (LevQFam.top X.E X.K n Q)).smul
        (g'.1, g'.2.1, ⟨fun P => ⟨_, hc P⟩, fun P _ => Subgroup.mem_top _⟩) p₀).2
      rw [hy] at a1 a2
      exact a2.trans a1.symm
  · rw [LevQFam.top_chr, LevQFam.top_chr]
end GlobalTheory.LvT.StartTie
