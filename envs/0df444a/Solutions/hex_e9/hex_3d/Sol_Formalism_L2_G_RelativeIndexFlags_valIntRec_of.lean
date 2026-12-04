-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.valIntRec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:38:07.95594+00:00
-- url     : https://prove2.me/submissions/0c63e179-1dd6-400b-a197-4893bacbbcee

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c1.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_IntSpanGSmul
import Theorems.hex_6c.hex_ed.Thm_Formalism_L2_G_RelativeIndexFlags_valIntAt_of
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_63.hex_0a.Thm_Formalism_L2_Forms_lamT_zero
import Theorems.hex_da.hex_51.Thm_Formalism_L2_G_Cmp_tEL_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
set_option maxHeartbeats 4000000
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution {T : ∀ u : D.what₂.Word, Forms0 D u} {Gt : GatTies D} {I : CmpIn D X} (hcore : WeylLatticeDescent)
    (hex : ∀ u w hg, ValEx ((T u).cls0).lev (embT D) D.what₂.embLL (D.gat u w hg)
      (locAt X u w hg I.B) (Gt.gat_pos u w hg) (embFr T u) ((T u).cls0).y)
    (hfrac : ∀ u w hg, IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf)
    (hB : RestExB D) (hlat : RestLatO T Gt I) (hchi : RestChi T) : ValIntRec T Gt I := by
  intro u w hg x i L c hL hpt
  have h := valIntAt_of (S := ((T u).cls0).lev) (emb := embT D) (embLL := D.what₂.embLL) (G := D.gat u w hg)
    (e := I.embW u w hg) (A := locAt X u w hg I.B) (pos := Gt.gat_pos u w hg) (embV := embFr T u)
    (yc := ((T u).cls0).y) hcore (hfrac u w hg) (tEL D) (tEL_emb D) (intW D.what₂.places w)
    (fun a => I.embW_int u w hg a) ((D.fm u).lam 0) (fun v s i => Gt.gat_lam u w hg v s i) (hex u w hg)
    (fun c B' => Formalism.L2.Forms.IsLocBasis (D.what₂.places.resChar w)
      (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) (clsCrd D u 0 (Nat.zero_le _) c)) B')
    (hB u w hg) (hlat u w hg) (hchi u w hg) x i L c hL hpt
  rw [h]
  constructor
  · intro h1 B' hB'
    obtain ⟨P, hP, hz⟩ := h1 B' hB'
    refine ⟨P, hP, fun z => ?_⟩
    have := hz (((T u).val0).eY z)
    rw [lamT_zero]
    rw [← this]
    show _ = (D.fm u).emb 0 x c (((T u).val0).eY.symm (((T u).val0).eY z))
    rw [Equiv.symm_apply_apply]
  · intro h1 B' hB'
    obtain ⟨P, hP, hz⟩ := h1 B' hB'
    refine ⟨P, hP, fun z => ?_⟩
    have := hz (((T u).val0).eY.symm z)
    rw [lamT_zero, Equiv.apply_symm_apply] at this
    exact this
end Formalism.L2.G.RelativeIndexFlags
