-- Prove2me | solution 1 for Formalism.L2.Col.DetChrChi.chiDetTie_of_reads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:51:22.774334+00:00
-- url     : https://prove2.me/submissions/2d0a9dbd-cd0c-4ff7-b038-b9c782a71cfa

import Definitions.hex_63.hex_3b.Def_Formalism_LocalToGlobal_Columns_DetChrOfChi
import Definitions.hex_e9.hex_48.Def_Formalism_LocalToGlobal_Columns_Target
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_bf.hex_a3.Def_Formalism_LocalToGlobal_Columns_DetChrChi
import Theorems.hex_02.hex_91.Thm_Formalism_L2_Col_DetChrChi_pt_of_reads
import Theorems.hex_17.hex_d4.Thm_Formalism_L2_Col_DetChrOf_chiDetTie_of_pt
import Theorems.hex_ba.hex_b6.Thm_Formalism_L2_Col_Val_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.DetChrChi
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
namespace Formalism.L2.Col.DetChrChi
theorem _root_.solution (D : D7) {σ₀ : X.K →+* ℂ} (K : KerAmbTied D X σ₀) (Dc : DetChr X R.m) (hc : CMData X.F X.E) (u : Pr.Word)
    (h : ChiReads W Λ D K Dc hc u) : ChiDetTie W Λ σ₀ Dc hc K.amb u :=
  DetChrOf.chiDetTie_of_pt W Λ σ₀ Dc hc K.amb u (fun a N => K.χ (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D a) (K.seam.lat N)))
    (fun _ _ _ _ => rfl) (pt_of_reads W Λ D K Dc hc u h)
end Formalism.L2.Col.DetChrChi
