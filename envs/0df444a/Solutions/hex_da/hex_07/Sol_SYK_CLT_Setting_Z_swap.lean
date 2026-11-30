-- Prove2me | solution 1 for SYK.CLT.Setting.Z_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:10:42.250891+00:00
-- url     : https://prove2.me/submissions/d0eb2d2a-1417-4592-8494-b1bf6b06cc8b

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Theorems.hex_a8.hex_49.Thm_SYK_partitionFunction_swap


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (i j : Fin (S.N n)) (hij : i ≠ j) :
    ∃ c : InteractionIndex (S.N n) q → ℝ,
      (∀ I, c I = 1 ∨ c I = -1) ∧
      ∀ g : InteractionIndex (S.N n) q → ℝ,
        S.Z β n (WithLp.toLp 2 fun I =>
          c I * g (MajoranaSystem.swapInteractionIndex i j I)) =
        S.Z β n (WithLp.toLp 2 g) := by
  obtain ⟨c, hc, hZ⟩ := partitionFunction_swap (S.params n) (S.majorana n) i j hij β
  refine ⟨c, hc, fun g => ?_⟩
  have h := hZ (fun I => couplingScale (S.params n) * g I)
  have hscale : (fun I => c I * (couplingScale (S.params n) *
      g (MajoranaSystem.swapInteractionIndex i j I))) =
      (fun I => couplingScale (S.params n) *
        (c I * g (MajoranaSystem.swapInteractionIndex i j I))) := by
    funext I
    ring
  erw [hscale] at h
  exact congrArg (fun z : ℂ => (z / (Fintype.card (S.d n) : ℂ)).re) h
end Setting
end SYK.CLT
