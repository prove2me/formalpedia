-- Prove2me | solution 1 for UpperTheory.V.Ws.Gys.gysinPs_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:24.232671+00:00
-- url     : https://prove2.me/submissions/ec847d1f-f744-494c-8e68-aa2384eb8602

import Definitions.hex_8c.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CoefFacts
import Definitions.hex_a6.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CupRaw
import Definitions.hex_98.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_OpenKer
import Definitions.hex_d4.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CupNorm
import Definitions.hex_87.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_CupSwap
import Definitions.hex_ce.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_SuppMMono
import Definitions.hex_7a.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_DataAl
import Definitions.hex_e3.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_RootCharactersNeOneAtBasepoint
import Definitions.hex_84.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ContResQ
import Definitions.hex_7e.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_GysinPsOf
import Theorems.hex_05.hex_5a.Thm_UpperTheory_V_Ws_Gys_cupEx
import Theorems.hex_bd.hex_ab.Thm_UpperTheory_V_Ws_Gys_mu_of
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_07.hex_f6.Thm_UpperTheory_V_Ws_Gys_cupSwap
import Theorems.hex_71.hex_4c.Thm_UpperTheory_V_Ws_Gys_dataAl
import Theorems.hex_4b.hex_96.Thm_UpperTheory_V_Ws_Gys_ob
import Theorems.hex_c1.hex_f5.Thm_UpperTheory_V_Ws_Gys_rootCharacters_ne_one_at_basepoint
import Theorems.hex_22.hex_91.Thm_UpperTheory_V_Ws_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws.Gys
theorem _root_.solution :
    CohomologyHyp → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (T : Tower D), T.Fit → ∀ (k : Type) [Field k] (a : c.O →+* k), (∀ x ∈ maximalIdeal c.O, a x = 0) → ∀ W : Finset ℕ, (∀ w ∈ W, w.Prime ∧ T.Splits w) → ∀ p : PD T.ι (G T.F Ω) k, (T.fr W).IsRes a p → Supp nM p.r →
      ∃ (W' : Finset ℕ) (s : PD T.ι (G T.F Ω) k), W ⊆ W' ∧ (∀ w ∈ W', w.Prime ∧ T.Splits w) ∧ (T.fr W').IsRes a s ∧ s.In qQ ∧ s.SameAl p ∧ Ent s.r (-wPs) := by
  intro P Ω _ _ _ l _ c D T hT k _ a ha W hW p hp hs
  have ok := fun W => (std P D T hT W c le_rfl).2 k a ha
  obtain ⟨-, r2, r3⟩ := Gys.rootCharacters_ne_one_at_basepoint (T.fr W) a (ok W)
  obtain ⟨x, x1, x2, x3, x4⟩ := Gys.dataAl (T.fr W) a p hp hs
  obtain ⟨W', s1, s2, hx, y, n, y1, y2, y3, ⟨g, hg⟩, hz⟩ := Gys.cupEx P D T hT k a ha W hW (-wPs) (-wAl) r2
    (by rw [add_comm]; exact r3) Unit (fun _ => x) fun _ => ⟨x1, x2⟩
  obtain ⟨z, z1, z2⟩ := hz ()
  have hmu := Gys.mu_of (T.fr W) a hp fun v s hs => hs.1
  obtain ⟨s, a1, a2, a3, a4, a5, -⟩ := Gys.ob (T.fr W') a (ok W') hmu x y (y * x - z) _ n (hx ()) x2 x3 y1 y2 y3
    (Gys.cupSwap (T.fr W') a _ _ y x z n _ y1 y3 (hx ()) x3 z1) (by
      show y T.g0 * x T.g0 - z T.g0 = 0
      rw [y2, z2, zero_mul, sub_zero])
  exact ⟨W', s, s1, s2, a1, a2, ⟨fun g => (a3 g).trans (x4 g).symm, a4⟩, g, 2, 0, by decide,
    a5 g ▸ mul_ne_zero hg (((T.fr W').χ 0 g).isUnit.map a).ne_zero⟩
end UpperTheory.V.Ws.Gys
