-- Prove2me | solution 1 for P2M_Formalism_L2_Col_fv_tie__f4f4cdfcf91c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:49:20.453639+00:00
-- url     : https://prove2.me/submissions/3b539d40-6eb0-4779-b914-6faacc62ddb4

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Theorems.hex_5e.hex_31.Thm_Formalism_L2_Col_fv_tieL
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_30.hex_3b.Thm_Formalism_L2_Col_sepElt_of_ok
import Theorems.hex_e4.hex_c6.Thm_Formalism_L2_Col_tieEV_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
namespace Formalism.L2.Col
theorem _root_.solution (y : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) (hyU : y ∈ UAd hc n) (d : DecoSet X.E n (Pr.vT u) Pr.vGs)
    (hd : decoOfD n (Pr.vT u) Pr.vGs c₀ y = d) (P : Pr.vT u) (z : Sp X.E n) (hzL : z ∈ d.1.Lsh)
    (ht : (((bc (prV (E := X.E) (tieEV hc hX hPr u P).1) y)⁻¹ :
          GL (Fin n) (X.E ⊗[X.F] (tieEV hc hX hPr u P).1.adicCompletion X.F)).1 *ᵥ
        fun a => inclE (F := X.F) ((tieEV hc hX hPr u P).1.adicCompletion X.F) (z a)) ∈
      baseDualV hc n (Pr.vT u) (tieEV hc hX hPr u P).1) :
    d.1.f P z = fvMe hc hX hPr u c₀ P (fLoc hc n (Pr.vT u) (tieEV hc hX hPr u P).1 ⟨_, ht⟩) :=
  fv_tieL hc n (tieEV hc hX hPr u P).1 (basePi_of_ok hX hPr u) Pr.vGs c₀ (sepElt_of_ok hPr u) y hyU d hd P
    (tieEV_over hc hX hPr u P) (tieInv_spec hPr u P) z hzL ht
end Formalism.L2.Col
