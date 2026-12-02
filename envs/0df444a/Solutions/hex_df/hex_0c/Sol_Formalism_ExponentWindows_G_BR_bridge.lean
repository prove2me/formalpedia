-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:04:05.990818+00:00
-- url     : https://prove2.me/submissions/8ca92b4b-df94-4bac-9e5b-d32d9ccf4b07

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_76.hex_ca.Thm_Formalism_ExponentWindows_G_BR_alg_ne
import Theorems.hex_86.hex_9a.Thm_Formalism_ExponentWindows_G_BR_isUnit_C_alg
import Theorems.hex_91.hex_ec.Thm_Formalism_ExponentWindows_G_BR_den_D
import Theorems.hex_55.hex_9d.Thm_Formalism_ExponentWindows_G_BR_level_iff
import Theorems.hex_65.hex_1d.Thm_Formalism_ExponentWindows_G_BR_pr_key
import Theorems.hex_d3.hex_d6.Thm_Formalism_ExponentWindows_G_PT_unit_smul_mem
import Theorems.hex_af.hex_4d.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_exists_Dc
import Theorems.hex_18.hex_0a.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_nbK_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {B : E.Base O}
  {n : ℕ} {V : Type} [AddCommGroup V] [Module (PowerSeries O) V] {L : E.Lat B n V} {c : ZMod n}
  {ell : ℕ} {H : ℕ → ℕ} {r : ℕ} {S : E.LevelData L c ell (abelian₂ B.p H ell) r} {LL : Type} [Field LL]
  [Algebra O LL] {Ks : ℕ → Type} [∀ s, CommRing (Ks s)] [∀ s, Algebra LL (Ks s)] {Δ D : Type}
  [AddCommGroup D] [Module LL D] {R : LevelModel S LL Ks Δ D} {η : ℕ} {kind : ℕ → Kind}
  {b : ℕ → ℕ} {lam : Fin r → D} {U : ℕ → Submodule O (Fin r → O)}
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (hϖ : Irreducible ϖ) (h : BridgeItems R ϖ η kind b lam U) :
    S.Bridge ϖ H b kind U := by
  have := h.frac
  refine ⟨fun y => forall₂_congr fun s hs => level_iff hϖ h hs y,
    fun y => forall₂_congr fun s hs => ?_⟩
  have hmono := nbK_mono (kind s) (b s) (Int.natCast_nonneg _) (UOf (kind s) (b s) η (R.Fil s))
  constructor
  · rintro ⟨e, he, hy⟩
    obtain ⟨d, hd⟩ := (R.mem_Dc s hs e).1 he
    obtain ⟨N, o, ho⟩ := den_D (LL := LL) hϖ lam h.lamSpan d
    refine ⟨o, N, (level_iff hϖ h hs _).1 ?_⟩
    rw [R.mem_Nb s hs, pr_key h hs y N o d e ho (hd s hs), ← R.mem_Nb s hs]
    exact Submodule.smul_mem _ _ hy
  · rintro ⟨o, N, hc⟩
    have h1 := (level_iff hϖ h hs _).2 hc
    have hne := alg_ne (LL := LL) hϖ N
    obtain ⟨e, he, hpe⟩ := exists_Dc R s hs
      ((algebraMap O LL (ϖ ^ N))⁻¹ • ∑ k, algebraMap O LL (o k) • lam k)
    refine ⟨e, he, ?_⟩
    rw [R.mem_Nb s hs, pr_key h hs y N o _ e (by rw [smul_smul, mul_inv_cancel₀ hne, one_smul]) hpe,
      R.pr_smul, R.ρ_C, h.kind_eq s hs, h.b_eq s hs, h.η_eq] at h1
    rw [R.mem_Nb s hs, h.kind_eq s hs, h.b_eq s hs, h.η_eq]
    exact unit_smul_mem hmono (isUnit_C_alg hne) h1
end Formalism.ExponentWindows.G.BR
