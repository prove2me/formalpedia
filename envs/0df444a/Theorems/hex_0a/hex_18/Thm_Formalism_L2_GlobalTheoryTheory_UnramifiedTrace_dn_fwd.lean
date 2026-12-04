-- Prove2me | Theorems.hex_0a.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dn_fwd
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dn_fwd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:22:07.916764+00:00
-- url     : https://prove2.me/theorems/0a18156d-edb9-5900-aca4-cef884de375d
-- title:
--   Unramified Trace: dn fwd
-- statement:
--   The Unramified Trace construction uses the dn fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DUPt0FOfVals.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DUPt0FOfVals.lean#L47-L56

import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
import Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
variable (T : Forms0 D u) {v : (D.mem u).A.vT} {c : (D.mem u).C.cls 0}
  {g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c)}
  {γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _))}
  {η : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)} {κ : T.cls0.lev.U}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dn_fwd (hD : DnMvL T v c g γ η κ) (m : Fin (D.R.N 0) → D.host.E)
    (hm : m ∈ Ld D u 0 (Nat.zero_le _) ((D.fm u).dn 0 v c g)) :
    γ.1.1 *ᵥ m ∈ Formalism.HermitianLatticesTheory.localization₂ (T.atT.Pv v) (clsCrd D u 0 (Nat.zero_le _) c) := by sorry
