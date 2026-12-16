-- Prove2me | solution 1 for Formalism.L2.Col.DetChrChi.repN_eq_globLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:31:57.977847+00:00
-- url     : https://prove2.me/submissions/d333c7c9-ba66-43c7-910a-d430250e42bb

import Definitions.hex_63.hex_3b.Def_Formalism_LocalToGlobal_Columns_DetChrOfChi
import Definitions.hex_e9.hex_48.Def_Formalism_LocalToGlobal_Columns_Target
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_bf.hex_a3.Def_Formalism_LocalToGlobal_Columns_DetChrChi
import Theorems.hex_d8.hex_bf.Thm_Formalism_L2_Col_decoOf_ptOf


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
namespace Formalism.L2.Col.DetChrChi
theorem _root_.solution (hc : CMData X.F X.E) (u : Pr.Word) (j : ℕ) (hS : DecoPtSurj hc (R.N j) (Pr.vT u) Pr.vGs)
    (cl : StCl W Λ u j) :
    repN W Λ u j cl = Formalism.UG.CS.globLat (F := X.F) (repPt W Λ hc u j cl) (stdLat X.E (R.N j)) := by
  have : NeZero (R.N j) := ⟨(R.N_pos j).ne'⟩
  have h1 := decoOf_ptOf hc (R.N j) (Pr.vT u) Pr.vGs hS ((stepGSD W Λ u j).outSec.rep cl)
  have hok := decorated_lattice_exists hc (R.N j) (Pr.vT u) Pr.vGs _ (ptOf hc (R.N j) (Pr.vT u) Pr.vGs ((stepGSD W Λ u j).outSec.rep cl)).2
  show ((stepGSD W Λ u j).outSec.rep cl).1.N = _
  rw [← h1]
  unfold decoOf
  rw [dif_pos hok]
  rfl
end Formalism.L2.Col.DetChrChi
