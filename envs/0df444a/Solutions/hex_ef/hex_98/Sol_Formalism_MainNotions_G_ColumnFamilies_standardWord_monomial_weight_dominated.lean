-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.standardWord_monomial_weight_dominated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:57:33.273912+00:00
-- url     : https://prove2.me/submissions/0e8c428b-d281-4725-b75e-cd48f0ffa5d2

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_3c.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_TorusComponentMemDominatedWeightPolynomials
import Theorems.hex_71.hex_f8.Thm_Formalism_MainNotions_G_ColumnFamilies_restAct
import Theorems.hex_9a.hex_31.Thm_Formalism_MainNotions_G_ColumnFamilies_monomialWeight_eq_letterWeight
import Theorems.hex_8d.hex_48.Thm_Formalism_MainNotions_G_ColumnFamilies_dominanceOrder_iff
import Theorems.hex_4f.hex_01.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A3ev_map_psi
import Theorems.hex_40.hex_5b.Thm_Formalism_MainNotions_G_ColumnFamilies_iv_inj
import Theorems.hex_48.hex_d9.Thm_Formalism_MainNotions_G_ColumnFamilies_restPathTo
import Theorems.hex_6b.hex_f1.Thm_Formalism_MainNotions_G_ColumnFamilies_restPsi
import Theorems.hex_fd.hex_64.Thm_Formalism_MainNotions_G_ColumnFamilies_restStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (hW : RestWord) (F : Type) [Field F] {N n : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ}
    (i : Fin (N + 1)) (P : PPath n N LL B) (I : ℤ → Finset (Fin n)) (hI : IsSt P.mu I)
    (k1 : Type) [CommRing k1] (φ : F →+* k1) (g0 g0inv : Matrix (Fin n) (Fin n) k1) (hg : g0 * g0inv = 1)
    (m : Fin N × Fin n →₀ ℕ)
    (hm : m ∈ (matrixSubst LL {j : Fin N | j.val < i.val} φ g0inv g0 (Psi F P.mu I)).support) :
    DomLE (wtS LL {j : Fin N | j.val < i.val} m) (P.mu i) := by
  classical
  have hidx : Formalism.InvariantFactorPaths.GelfandTsetlinBases.IsIndex (pEnd P.mu) I := ((restStd n N P.mu I).1 hI).1
  have hidx' : Formalism.InvariantFactorPaths.GelfandTsetlinBases.IsIndex (ext P.mu N) I := by rw [ext_last]; exact hidx
  have hpath := restPathTo n N LL B P
  have h1 := hW k1 n N i.val (isV LL) (Bn B) (ext P.mu) I g0inv g0 (mul_eq_one_comm.1 hg) hpath hidx'
    (Nat.lt_succ_iff.1 i.2) (m.mapDomain (iv N n)) ?_
  · rw [monomialWeight_eq_letterWeight, ext_val] at h1
    exact (dominanceOrder_iff _ _).2 h1
  · rw [← Formalism.InvariantFactorPaths.GelfandTsetlinBases.A3ev.map_psi φ hpath hidx', ← restPsi F n N LL B P I hidx,
      ← restAct F k1 N n i.val LL φ g0inv g0, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_rename_mapDomain _ (iv_inj N n)]
    exact MvPolynomial.mem_support_iff.1 hm
end Formalism.MainNotions.G.ColumnFamilies
