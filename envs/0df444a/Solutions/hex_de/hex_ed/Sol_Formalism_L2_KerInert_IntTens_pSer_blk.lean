-- Prove2me | solution 1 for Formalism.L2.KerInert.IntTens.pSer_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:08:43.804592+00:00
-- url     : https://prove2.me/submissions/81728fa9-d235-4dd3-af30-00801e5c34bf

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_be.hex_0c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsIntTens
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_c7.hex_63.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_KerJet
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IntTens
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
variable {D : D7} {N N' n n' m m' : ℕ} (eR : Fin N' ≃ Fin n' × Fin m') (eC : Fin N ≃ Fin n × Fin m)
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.KerInert.IntTens
theorem _root_.solution (hTB : TaylorProductOverBlocks) (G : Fin n' → Fin n → VC D m m' → ℂ) (hG : ∀ I J, AlgEnt D (G I J)) :
    pSer D lam (fun z => ∏ I, ∏ J, G I J (blkPt D eR eC I J z)) =
      ∏ I, ∏ J, MvPowerSeries.rename (blkIdx D eR eC I J) (pSer D lam (G I J)) := by
  have hT := hTB D N N' n n' m m' eR eC G (fun I J => (hG I J).1)
  let TQ : Fin n' → Fin n → MvPowerSeries (D.what₂.Tau × Fin m' × Fin m) Qbar :=
    fun I J β => ⟨taylor D (G I J) β, (hG I J).2 β⟩
  have h1 : ∀ I J, taylorSer D (G I J) = MvPowerSeries.map (algebraMap Qbar ℂ) (TQ I J) := by
    intro I J; ext β; rfl
  have h2 : ∀ I J, pSer D lam (G I J) = MvPowerSeries.map lam (TQ I J) := by
    intro I J; ext β
    show lamC lam (taylor D (G I J) β) = lam (TQ I J β)
    unfold lamC
    rw [dif_pos ((hG I J).2 β)]
  ext α
  change lamC lam (MvPowerSeries.coeff α (taylorSer D (fun z => ∏ I, ∏ J, G I J (blkPt D eR eC I J z)))) = _
  rw [hT]
  simp_rw [h1, h2, MvPowerSeries.rename_map, ← map_prod]
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
  unfold lamC
  split_ifs with h
  · rfl
  · exact absurd (SetLike.coe_mem _) h
end Formalism.L2.KerInert.IntTens
