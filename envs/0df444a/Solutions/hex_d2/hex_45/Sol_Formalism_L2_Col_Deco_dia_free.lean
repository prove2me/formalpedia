-- Prove2me | solution 1 for Formalism.L2.Col.Deco.dia_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:01:44.944966+00:00
-- url     : https://prove2.me/submissions/b68f0692-3419-4f1d-a1d9-2d6adcb65602

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Col_stab0
import Theorems.hex_74.hex_c0.Thm_Formalism_L2_Col_Deco_stab0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
open NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco
theorem _root_.solution (hpos : ∀ x : Sp E n, x ≠ 0 → 0 < Algebra.trace ℚ E (hStd E n x x))
    {d : Deco E n ST SG} (hd : d.Ok) {ga : Sp E n ≃ₗ[E] Sp E n} (hga : ga ∈ UF E n)
    {h : GLG E n SG} {c : DiaG E ST} (hfix : d.act ga h = d.dia c)
    (w : SG) {g : ℕ} (hg : g.Prime) (hgw : (g : 𝓞 E) ∈ w.1.asIdeal)
    (hbig : finrank ℚ E * n + 1 < g)
    (hu : IsNilpotent (((h w : GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)) :
      Matrix (Fin n) (Fin n) (𝓞 E ⧸ w.1.asIdeal)) - 1)) : ga = 1 ∧ h = 1 ∧ c = 1 := by
  obtain ⟨h1, h2⟩ := Deco.stab0 hpos hd hga (by rw [hfix]; rfl) (by rw [hfix]; rfl) w hg hgw hbig hu
  refine ⟨h1, h2, ?_⟩
  funext P
  obtain ⟨x, -, hx⟩ := hd.f_ne P
  have := congrFun (congrFun (congrArg Deco.f hfix) P) x
  rw [h1] at this
  have e : d.f P x = (c P).1 * d.f P x := this
  have : ((c P).1 - 1) * d.f P x = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
  have hP : (c P).1 - 1 = 0 := (mul_eq_zero.mp this).resolve_right hx
  exact Units.ext (sub_eq_zero.mp hP)
end Deco
end Formalism.L2.Col
