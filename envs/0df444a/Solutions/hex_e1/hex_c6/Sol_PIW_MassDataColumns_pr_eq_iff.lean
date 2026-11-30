-- Prove2me | solution 1 for PIW.MassDataColumns.pr_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:58.312006+00:00
-- url     : https://prove2.me/submissions/9c64b075-3dcf-4701-90d0-f0d7e7b73722

import Definitions.hex_5a.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffFlagC
import Definitions.hex_21.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HSubCmp
import Theorems.hex_ec.hex_26.Thm_MassDataIdxSpl_fst_apply_alt
import Theorems.hex_49.hex_28.Thm_MassDataIdxSpl_snd_apply_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MassDataIdxSpl MassDataIdxStIm
open scoped TensorProduct
variable {F E R : Type} [Field F] [Field E] [Algebra F E] [Field R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (θ : R ⊗[F] E ≃ₐ[R] R × R)
namespace PIW.MassDataColumns
theorem _root_.solution {m : Type} (v w : m → R ⊗[F] E) : v = w ↔ pr1 θ v = pr1 θ w ∧ pr2 θ v = pr2 θ w := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext i
    apply θ.injective
    have e1 := congrFun h1 i
    have e2 := congrFun h2 i
    rw [fst_apply_alt, fst_apply_alt] at e1
    rw [snd_apply_alt, snd_apply_alt] at e2
    exact Prod.ext e1 e2
end PIW.MassDataColumns
