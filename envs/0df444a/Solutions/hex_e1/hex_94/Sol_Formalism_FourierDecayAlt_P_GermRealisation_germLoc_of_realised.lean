-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRealisation.germLoc_of_realised
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:06:11.960853+00:00
-- url     : https://prove2.me/submissions/f17e298d-eed3-489b-9cdd-42eeaaab08db

import Definitions.hex_38.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocTail
import Definitions.hex_5c.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfRealised
import Theorems.hex_36.hex_db.Thm_Formalism_FourierDecayAlt_P_GermRealisation_GermReal_germD
import Theorems.hex_fc.hex_37.Thm_Formalism_FourierDecayAlt_P_GermRealisation_GermReal_nhat_eq
import Theorems.hex_39.hex_34.Thm_Formalism_FourierDecayAlt_P_GermRealisation_ae_ne_zero
import Theorems.hex_c4.hex_59.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_germLoc_tail


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRealisation
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBK Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
attribute [instance] GermReal.nag GermReal.ips GermReal.cs
namespace Formalism.FourierDecayAlt.P.GermRealisation
theorem _root_.solution {S : C.HidaSetting E Wp Wq} {v : Fin S.f} (hR : GermRealised S v) (hC : GermCont S v) :
    KB.GermLoc S v := by
  intro ε hε b s hb hs hbs a ha Y hY hB
  obtain ⟨B, hB⟩ := hB
  obtain ⟨R⟩ := hR ε hε b s hb hs hbs a ha Y hY
  have G := R.germD hs B hB
  obtain ⟨hint, rest⟩ := G.germLoc_tail
    (fun p q => KB.gN S v ε (b + s - 2) a (p.1 ++ [(s - 1, p.2⁻¹)]) (q.1 ++ [(s - 1, q.2⁻¹)]))
    (fun h hh h' hh' x x' hx hx' => R.gram h hh h' hh' x x' hx hx')
    (KB.hatB S v ε b s a) (fun σ h hh h' hh' => R.nhat_eq hh hh' σ)
  refine ⟨fun h hh h' hh' => ⟨hC ε hε b s hb hs hbs a ha h h' (hY h hh) (hY h' hh'), ?_⟩, rest⟩
  have hae : (fun z => ((KB.dlB S b s : ℝ) : ℂ) * ⟪bz s (R.bt h) z, bz s (R.bt h') z⟫_ℂ) =ᵐ[volume]
      fun z => KB.gN S v ε (b + s - 1) a (h ++ [(s, z)]) (h' ++ [(s, z)]) := by
    filter_upwards [ae_ne_zero] with z hz
    exact (R.dens h hh h' hh' z hz).symm
  exact ((hint h hh h' hh').const_mul _).congr hae
end Formalism.FourierDecayAlt.P.GermRealisation
