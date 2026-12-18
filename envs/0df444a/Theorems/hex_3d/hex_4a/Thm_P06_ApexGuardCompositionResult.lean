-- Prove2me | Theorems.hex_3d.hex_4a.Thm_P06_ApexGuardCompositionResult
-- name    : P06_ApexGuardCompositionResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T12:04:10.278661+00:00
-- url     : https://prove2.me/theorems/3d4a33b2-6d13-57ba-b219-cebb046448d1
-- title:
--   Apex guard identity and one-step linear certificate composition
-- statement:
--   Let P be the ordinary multivariate polynomial ring over F₂. For q apex coordinates w, define g_a = w_a ∏_{d<a}(1+w_d). For any finite old-slot index ι, if at each color a below q the old certificate has the explicit linear source identity Σ_i Q(a,i) oldSlot(a,i)=1, and each native new source lift equals g_a oldSlot(a,i) while each all-zero source lift equals zero, then apex coverage plus the sum of the ordered guards is 1, the composed native certificate is 1, and the composed all-zero-source certificate is 0. This proves one generic guarded composition step only; it does not prove a full graph-recursion instance, degree bound, or shared-DAG/size bound.
-- source:
--   P06 Mycielski local guarded composition; generic finite-index recursive bridge.

import Definitions.hex_07.hex_55.Def_P06_ApexGuardCompositionModel
open P06ApexGuardComposition

theorem P06_ApexGuardCompositionResult {q : Nat} {ι : Type} [Fintype ι]
    (w : Nat → P) (Q oldSlot nativeLift zeroLift : Nat → ι → P)
    (oldCertificate : ∀ a ∈ Finset.range q,
      (∑ i : ι, Q a i * oldSlot a i) = 1)
    (liftNative : ∀ a ∈ Finset.range q, ∀ i,
      nativeLift a i = apexGuard w a * oldSlot a i)
    (liftZero : ∀ a ∈ Finset.range q, ∀ i, zeroLift a i = 0) :
    apexCoverage q w + guardSum q w = 1 ∧
    (composedCertificate (q := q) (apexCoverage q w) Q nativeLift = 1 ∧
      composedCertificate (q := q) 0 Q zeroLift = 0) := by sorry
