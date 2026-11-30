-- Prove2me | Theorems.hex_26.hex_15.Thm_Erdos273_reciprocal_prefixes_11
-- name    : Erdos273.reciprocal_prefixes_11
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T21:07:42.597679+00:00
-- url     : https://prove2.me/theorems/26153eb6-915c-4686-8eba-195e48e0c22b
-- title:
--   Erdős 273 reciprocal certificate, part 11
-- statement:
--   In the reciprocal-sum certificate for Erdős problem 273, take the exponents of the primes $2,3,5,7,11,13,17,19,23$ in the half-period. A prefix specifies the exponents of the first one to four primes in that order. The certificate returns true on every branch with one of the following prefixes.
--
--   $(7)$, $(8)$, $(9)$, $(10)$, $(11)$, $(12)$, $(13)$, $(14)$, $(15)$, $(16)$, $(17)$, $(18)$, $(19)$, $(20)$, $(21)$.
--
--   The checks supply the corresponding cases of the finite certificate for the reciprocal bound below eight million.
-- source:
--   https://prove2.me/theorems/daa3a2af-7381-4049-b045-fad3b2ca27ba

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
open Erdos273

theorem Erdos273.reciprocal_prefixes_11 :
    (∀ f : ℕ, pairCertificatePublic 7 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 8 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 9 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 10 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 11 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 12 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 13 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 14 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 15 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 16 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 17 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 18 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 19 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 20 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 21 f = true) := by sorry
