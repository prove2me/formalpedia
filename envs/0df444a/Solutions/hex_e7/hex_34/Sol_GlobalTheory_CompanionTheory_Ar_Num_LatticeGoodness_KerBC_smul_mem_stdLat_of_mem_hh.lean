-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.smul_mem_stdLat_of_mem_hh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:10:45.122453+00:00
-- url     : https://prove2.me/submissions/4e508240-9ee6-4413-9428-7ecd20b7175c

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_ae.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeQuotientStatement
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_5a.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeBaseChangeFree
import Theorems.hex_d6.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_mem_stdLat
import Theorems.hex_46.hex_be.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_stdLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
open GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type}
    [Zero F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s)
    (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : F → Ω)
    (hw : mulLat w (stdLat R _) ≤ D.af R p χ) {v : Fin n → Ω} (hv : v ∈ D.hh R p χ) :
    w • v ∈ stdLat R _ := by
  classical
  rw [mem_stdLat]
  intro j
  have h1 : (Pi.single j 1 : Fin n → Ω) ∈ stdLat R (Fin n) := by
    rw [mem_stdLat]
    intro k
    rw [Pi.single_apply]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  have hl : w • (Pi.single j 1 : Fin n → Ω) ∈ D.af R p χ := hw ⟨_, h1, rfl⟩
  unfold LieLatticeData.hh dotDual at hv
  simp only [AddSubgroup.mem_iInf] at hv
  have h2 : (w • (Pi.single j 1 : Fin n → Ω)) ⬝ᵥ v ∈ R := hv _ hl
  have h3 : (w • (Pi.single j 1 : Fin n → Ω)) ⬝ᵥ v = (w • v) j := by
    simp [smul_dotProduct, single_one_dotProduct]
  rwa [h3] at h2
end GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
