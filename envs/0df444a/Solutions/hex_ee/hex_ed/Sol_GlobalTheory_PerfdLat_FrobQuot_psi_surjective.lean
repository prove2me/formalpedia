-- Prove2me | solution 1 for GlobalTheory.PerfdLat.FrobQuot.psi_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:36:18.376036+00:00
-- url     : https://prove2.me/submissions/6e19f63f-c6bb-45ea-86a5-ecf914eea705

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_13.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccSubOneDvd
import Theorems.hex_32.hex_61.Thm_GlobalTheory_PerfdLat_FrobQuot_psi_cls
import Theorems.hex_a6.hex_7b.Thm_GlobalTheory_PerfdLat_zeta_sub_one_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.FrobQuot
variable {p : ℕ} [Fact p.Prime] (D : PrismData p) {S : CycPerfd p} {G : PDivGroup p S.R} (c : ConstTate (eps S) G)
namespace GlobalTheory.PerfdLat.FrobQuot
theorem _root_.solution (r : ℕ) : Function.Surjective (psi D c r) := by
  intro q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨k', hk', hy⟩ := (mem_H D c r y).1 y.2
  obtain ⟨d, hd⟩ := zeta_sub_one_dvd S (r + 1)
  set k := piMap (phiInv p S.R) (Fin G.height) k'
  have hk : piMap frobenius _ k = k' := funext fun j => Dieudonne.frobenius_phiInv _
  have hkK : k ∈ K D c (r + 2) := (mem_K_succ D c (r + 1) k).2 (hk ▸ hk')
  have hx : d • piMap (fontaineTheta S.R p) _ k ∈ H D c (r + 1) :=
    (mem_H D c (r + 1) _).2 ⟨k, hkK, by rw [smul_smul, ← hd]⟩
  refine ⟨cls D c (r + 1) ⟨_, hx⟩, psi_cls D c (k := k) ⟨by rw [smul_smul, ← hd], by rw [hk]; exact hy⟩⟩
end GlobalTheory.PerfdLat.FrobQuot
