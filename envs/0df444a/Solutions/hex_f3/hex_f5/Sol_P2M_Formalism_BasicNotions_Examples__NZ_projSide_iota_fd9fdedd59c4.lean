-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_projSide_iota_fd9fdedd59c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:06:20.79248+00:00
-- url     : https://prove2.me/submissions/b46fdd8b-a5b5-400c-a14b-6f5e5ba82957

import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Definitions.hex_81.hex_c1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
import Theorems.hex_e9.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projSide_down_cast_562e800a13ef
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7) (c : CentralCharacterOne D)
  (χ0 : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] ℂ) (h0 : χ0 ⟨D.ntypes.e0, c.cen⟩ = 0)
  (hm : D.R.m ≠ 0) {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
local notation "PS" => (projSide D c χ0 h0 hm b a n1 hn h1)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (μ) : (PS).iota μ = prB b a (hn.trans h1) :=
  LinearMap.ext fun x => LinearMap.congr_fun (projSide_down_cast D c χ0 h0 hm b a n1 hn h1 μ D.R.m hm) x
end Formalism.BasicNotions.Examples₂.NZ
