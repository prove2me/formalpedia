-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha.hw_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:30:42.52218+00:00
-- url     : https://prove2.me/submissions/fe73f0d1-ce28-4b37-bc9b-98b301fb44d4

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_46.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalBilinearTermProductStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_78.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsoPowOneLawFormulaStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_07.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalLinearTermCompositionStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_d7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransport
import Theorems.hex_40.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_composition_assoc_no_constant
import Theorems.hex_3e.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_cc_ptPow
import Theorems.hex_b5.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_cc_frobPt
import Theorems.hex_72.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_lin_frobPt
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsoAlpha_frobenius_point_commutes_composition
import Theorems.hex_13.hex_48.Thm_GlobalTheory_T_formal_linear_term_composition
import Theorems.hex_fe.hex_bd.Thm_GlobalTheory_T_multiplication_by_p_factors_frobenius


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O] (p : ℕ) [Fact p.Prime] [CharP R p]
variable {B B₂ : FB R d O} {φ ψ : Pt R 1 d} {lam : PS R 2 d}
namespace GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
theorem _root_.solution (h : IsIso B B₂ φ ψ lam) : lin φ 1 * hw B₂ p = hw B p * (lin φ 1).map (· ^ p) := by
  obtain ⟨V, cV, eV, lV⟩ := GlobalTheory.T.multiplication_by_p_factors_frobenius R p d O B
  obtain ⟨V₂, cV₂, eV₂, lV₂⟩ := GlobalTheory.T.multiplication_by_p_factors_frobenius R p d O B₂
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.2 hp
  have e := h.act (p : O)
  rw [eV₂, eV, composition_assoc_no_constant V _ φ (cc_ptPow hp 0) h.c₁, frobenius_point_commutes_composition p h.c₁] at e
  have l1 := ((GlobalTheory.T.formal_linear_term_composition R d φ V₂ h.c₁ cV₂).2.2 p hp1).2
  have l2 := ((GlobalTheory.T.formal_linear_term_composition R d V (frobPt p φ) cV (cc_frobPt p h.c₁)).2.2 p hp1).2
  rw [← lV₂, ← lV, ← lin_frobPt, ← l1, ← l2, e]
end GlobalTheory.CompanionTheory.Ar.Conj.IsoAlpha
