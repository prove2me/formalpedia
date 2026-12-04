-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.eq_of_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:31:23.071327+00:00
-- url     : https://prove2.me/submissions/08a029d0-31ee-4779-9155-27b34afc9033

import Mathlib
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Theorems.hex_d4.hex_4d.Thm_Formalism_L2_SG_Pf_FibreCounting_inv_fix
import Theorems.hex_d0.hex_d7.Thm_Formalism_L2_SG_Pf_FibreCounting_nlam_of_sub
import Theorems.hex_cd.hex_fb.Thm_Formalism_L2_SG_Pf_FibreCounting_nlam_congr
import Theorems.hex_41.hex_27.Thm_Formalism_L2_SG_Pf_FibreCounting_fib_dec
import Theorems.hex_4d.hex_22.Thm_Formalism_L2_SG_Pf_FibreCounting_gterm_eq
import Theorems.hex_fd.hex_c8.Thm_Formalism_L2_SG_Pf_isAutLam_inv
import Theorems.hex_1a.hex_82.Thm_Formalism_L2_SG_Pf_nlamPf_inv
import Theorems.hex_b2.hex_49.Thm_Formalism_L2_SG_Pf_nlamPf_mul
import Theorems.hex_d6.hex_f8.Thm_Formalism_L2_SG_Pf_nlam_conj
import Theorems.hex_63.hex_c1.Thm_P2M_Formalism_L2_SG_Pf_FibreCounting_lam__eq_5f005e5427e5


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution {s₀ s s' : TT Y u u'} (h : s₀.toTerm = s.toTerm) (h' : s₀.toTerm = s'.toTerm)
    {n n' ν ν' c c' : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hn : n ∈ NLam s₀.lam (lf D (X.Fu u))) (hn' : n' ∈ NLam s₀.lam (lf D (X.Fu u)))
    (hν : ν ∈ NLam s₀.lam' (lf D (X.Fu u'))) (hν' : ν' ∈ NLam s₀.lam' (lf D (X.Fu u')))
    (hc : c ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hc' : c' ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hg : Formalism.HermitianLatticesTheory.gmap c s₀.lam' = s₀.lam') (hg' : Formalism.HermitianLatticesTheory.gmap c' s₀.lam' = s₀.lam')
    (hfix : ∀ a, c ((X.Fu u').fvec a) = (X.Fu u').fvec a) (hfix' : ∀ a, c' ((X.Fu u').fvec a) = (X.Fu u').fvec a)
    (he : s.lin = n * s₀.lin * ν * c) (he' : s'.lin = n' * s₀.lin * ν' * c')
    (hq : ∀ y ∈ perpS (VS D) (X.Fu u').X, c y - c' y ∈ (X.Fu u').X) : s = s' := by
  have hl : s₀.lam = s.lam := (fib_dec h).1
  have hl2 : s₀.lam = s'.lam := (fib_dec h').1
  have hm : s₀.lam' = s.lam' := lam'_eq h
  have hm2 : s₀.lam' = s'.lam' := lam'_eq h'
  have hA : IsAutLam (VS D) s₀.lam' c := ⟨hc, hg⟩
  have hA' : IsAutLam (VS D) s₀.lam' c' := ⟨hc', hg'⟩
  have hb := nlam_of_sub (X.Fu u') hA hA' hfix hfix' hq
  have hνν : c⁻¹ * (ν⁻¹ * ν') * c⁻¹⁻¹ ∈ NLam s₀.lam' (lf D (X.Fu u')) :=
    Formalism.L2.SG.Pf.nlam_conj (Formalism.L2.SG.Pf.isAutLam_inv hA) (fun a => (inv_fix (X.Fu u') hfix a).symm)
      (Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_inv hν) hν')
  rw [inv_inv] at hνν
  refine gterm_eq (hl.symm.trans hl2) (hm.symm.trans hm2) ⟨n' * n⁻¹,
    nlam_congr hl (Formalism.L2.SG.Pf.nlamPf_mul hn' (Formalism.L2.SG.Pf.nlamPf_inv hn)),
    (c⁻¹ * (ν⁻¹ * ν') * c) * (c⁻¹ * c'), nlam_congr hm (Formalism.L2.SG.Pf.nlamPf_mul hνν hb), ?_⟩
  rw [he, he']
  group
end Formalism.L2.SG.Pf.FibreCounting
