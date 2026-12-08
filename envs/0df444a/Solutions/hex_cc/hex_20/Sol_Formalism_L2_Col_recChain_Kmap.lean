-- Prove2me | solution 1 for Formalism.L2.Col.recChain_Kmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:00:47.31406+00:00
-- url     : https://prove2.me/submissions/e95a797d-7715-4a84-ad75-bc35be137305

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (σ₀ : X.K →+* ℂ) (G : ChainGlob W σ₀) (u : Pr.Word) (A : ChainArg W Λ G u) (i : ℕ)
    (L : StCl W Λ u i) (L' : StCl W Λ u (i + 1)) (x : (stepGSD W Λ u i).V) :
    (recChain hX σ₀ G u A).Kmap i L L' ((stepEv W Λ σ₀ G.hσ u i).ev x) =
      (stepEv W Λ σ₀ G.hσ u (i + 1)).ev
        ((A.kk i).k ((stepGSD W Λ u i).outSec.rep L) ((stepGSD W Λ u (i + 1)).outSec.rep L') x) := by
  set r := σ₀ (rhoK W Λ G.chr u i L : X.K) with hr
  set r' := σ₀ (rhoK' W Λ G.chr u i L' : X.K) with hr'
  have h0 : r * r' ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h; have := rhoK_norm G u i L; rw [← hr, h, norm_zero] at this; exact zero_ne_one this
    · intro h; have := rhoK'_norm G u i L'; rw [← hr', h, norm_zero] at this; exact zero_ne_one this
  funext (y' : FrS X σ₀ (R.N (i + 1)))
  refine (congrArg (fun z : ℂ => (r * r') * z) (congrFun (A.unf_ev i L L' x) y')).trans ?_
  show (r * r') * ((r * r')⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
end Formalism.L2.Col
