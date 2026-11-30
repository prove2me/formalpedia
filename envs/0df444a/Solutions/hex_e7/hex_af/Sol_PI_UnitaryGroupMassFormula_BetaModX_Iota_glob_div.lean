-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.Iota.glob_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:52:03.486231+00:00
-- url     : https://prove2.me/submissions/70ba34ae-1609-4ebc-841d-03c5de91bda3

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_8e.hex_d1.Def_Lemmata_GeneralBFactThirdSide_Imports
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
import Theorems.hex_3d.hex_7e.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_mem_of_local
import Theorems.hex_70.hex_cd.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_int_val
import Theorems.hex_d7.hex_bc.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_loc_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX PI.UnitaryGroupMassFormula.BetaModX.Iota
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaModX.Iota
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (g : ℕ) (hg : g ≠ 0)
    {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (hfix : IsFixedConv Λ g F)
    (hadm : IsAdmissible Λ g F F') (w : S.V) (hwΛ : w ∈ Λ) (hwo : w ∈ orth S (Xsp F')) (e : S.V)
    (heΛ : e ∈ Λ) (heX : e ∈ Xsp F) : S.hT w e ∈ Submodule.span (𝓞 E) {((g : 𝓞 E) : E)} := by
  have hg' : (g : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hg
  apply mem_of_local _ _ (g : 𝓞 E) hg'
  · obtain ⟨o, ho⟩ := int_val hU hwΛ heΛ
    rw [Submodule.mem_span_singleton]
    refine ⟨o, ?_⟩
    rw [← ho, Algebra.smul_def, Algebra.smul_def, mul_comm]
  intro P hgP
  have := P.isPrime
  obtain ⟨c, _, hc1, hloc⟩ := hfix.1 P
  have hc : ∀ a, c a = 1 := hc1 hgP
  have heL : e ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (XLam Λ F) := ⟨1, P.asIdeal.primeCompl.one_mem, by
    rw [one_smul]; exact ⟨heΛ, heX⟩⟩
  rw [hloc] at heL
  obtain ⟨t, ht, hte⟩ := heL
  set Q := Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Submodule.span (𝓞 E) {((g : 𝓞 E) : E)}) with hQ
  have hspan : Submodule.span (𝓞 E) (Set.range fun a => c a • F.fl.e a) ≤
      Q.comap ((S.hT w).restrictScalars (𝓞 E)) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    show S.hT w (c a • F.fl.e a) ∈ Q
    rw [hc a, one_smul]
    exact loc_div Λ hU g F F' hadm w hwΛ hwo P hgP a
  have h1 : S.hT w (t • e) ∈ Q := hspan hte
  obtain ⟨s, hs, hse⟩ := h1
  refine ⟨s * t, fun hst => (P.isPrime.mem_or_mem hst).elim hs ht, ?_⟩
  rw [← algebraMap_smul E t e, LinearMap.map_smul, algebraMap_smul] at hse
  rw [mul_smul]
  exact hse
end PI.UnitaryGroupMassFormula.BetaModX.Iota
