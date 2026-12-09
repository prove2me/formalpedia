-- Prove2me | solution 1 for Formalism.L2.Col.twZr_parL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:42:02.440125+00:00
-- url     : https://prove2.me/submissions/e5daae6f-2264-46b2-b9fd-a929cc078384

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Theorems.hex_3f.hex_d7.Thm_Formalism_L2_Col_rank_zero_eq_k
import Theorems.hex_69.hex_29.Thm_Formalism_L2_Col_ciMem_sclLat
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution (P : HeightOneSpectrum (𝓞 X.E)) (v : Sp X.E (R.N 0 + cOf R 0)) :
    v ∈ LocE.parL P (qOf P) (R.k + 0) (R.N 0) (cOf R 0) ↔ ∀ l, IntAt P (v l) := by
  unfold LocE.parL
  rw [ciMem_sclLat]
  have hN := rank_zero_eq_k (R := R)
  refine forall_congr' fun l => ?_
  rw [if_neg (by omega), zpow_zero, inv_one, one_mul]
end Formalism.L2.Col
