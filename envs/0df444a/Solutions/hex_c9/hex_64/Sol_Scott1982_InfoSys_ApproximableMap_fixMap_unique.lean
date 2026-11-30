-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.fixMap_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:08.107218+00:00
-- url     : https://prove2.me/submissions/11d6c031-e034-4628-adeb-380758326c65

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Theorems.hex_73.hex_df.Thm_Scott1982_InfoSys_ApproximableMap_fixElement_unique
import Theorems.hex_3c.hex_97.Thm_Scott1982_InfoSys_ApproximableMap_ext_iff_toElement
import Theorems.hex_84.hex_33.Thm_Scott1982_InfoSys_approxMap_toElement_element_toApproxMap


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (φ : ApproximableMap (functionSystem A A) A)
    (hpre : ∀ f : ApproximableMap A A,
      f.toElement (φ.toElement (approxMap_toElement A A f)) ≤
        φ.toElement (approxMap_toElement A A f))
    (hleast : ∀ f : ApproximableMap A A, ∀ x : A.Element,
      f.toElement x ≤ x → φ.toElement (approxMap_toElement A A f) ≤ x) :
    φ = fixMap A :=
  (ext_iff_toElement φ (fixMap A)).2 fun g => by
    let hf := element_toApproxMap A A g
    have hg : approxMap_toElement A A hf = g :=
      approxMap_toElement_element_toApproxMap A A g
    rw [← hg]
    exact fixElement_unique A hf (φ.toElement (approxMap_toElement A A hf))
      (hpre hf) (hleast hf)
end Scott1982.InfoSys.ApproximableMap
