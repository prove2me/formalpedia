-- Prove2me | solution 1 for GlobalTheory.Doubling.exists_aH_eq_of_mem_ratPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:59.5444+00:00
-- url     : https://prove2.me/submissions/fbc9c446-3ab9-4785-a66a-4f780006ff14

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_e7.hex_aa.Thm_GlobalTheory_Doubling_diagH_mem_siegelH
import Theorems.hex_04.hex_12.Thm_GlobalTheory_Doubling_aH_diagH
import Theorems.hex_26.hex_36.Thm_GlobalTheory_AdelicU_range_ratEmb
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable (h : Q = dblGram finSumFinEquiv J)
omit [NumberField E]
namespace GlobalTheory.Doubling
theorem _root_.solution (p : siegelH (AF F) σ Q) (hp : (p : GAd σ Q) ∈ AdelicU.ratPts σ Q) :
    ∃ x : Eˣ, aH _ σ Q p = Units.map (inclR (F := F) (AF F)).toMonoidHom x := by
  have : Nontrivial (AF F) := (show Nontrivial (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) from inferInstance)
  rw [← range_ratEmb σ Q] at hp
  obtain ⟨γ, hγ⟩ := hp
  have hγ' : diagH σ Q (AF F) γ ∈ siegelH (AF F) σ Q := by
    have e1 : diagH σ Q (AF F) γ = (p : GAd σ Q) := hγ
    rw [e1]
    exact p.2
  have hs : γ ∈ siegelRat σ Q := diagH_mem_siegelH.1 hγ'
  refine ⟨aOf finSumFinEquiv (UJ (σ : E →+* E) Q).subtype ⟨γ, hs⟩, ?_⟩
  rw [← aH_diagH hs hγ']
  congr 1
  exact Subtype.ext hγ.symm
end GlobalTheory.Doubling
